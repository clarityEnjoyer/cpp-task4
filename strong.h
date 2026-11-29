#ifndef STRONG_H
#define STRONG_H

#include <compare>
#include <concepts>
#include <cstddef>
#include <functional>
#include <ostream>
#include <type_traits>
#include <utility>

// A set of skills. Sets may be nested; strong treats a set as its contents.
template <typename... Skills>
struct skills {};

// Families of built-in skills. At most one explicitly listed skill may belong
// to a given family.
namespace ops {
struct access {};
struct addition {};
struct scaling {};
struct equality {};
struct ordering {};
struct printing {};
struct hashing {};
} // namespace ops

namespace strong_detail {

// Wraps a skill list in a value, so that lists can be joined by folding
// operator+ inside decltype.
template <typename List>
struct box {
    using type = List;
};

// Used only in unevaluated context, hence declared but never defined.
template <typename... As, typename... Bs>
consteval auto
operator+(box<skills<As...>>, box<skills<Bs...>>) -> box<skills<As..., Bs...>>;

template <typename... Lists>
using concat_t =
    typename decltype((box<skills<>>{} + ... + box<Lists>{}))::type;

// Replaces every (possibly nested) skill set with its contents, keeping order.
template <typename Skill>
struct flatten {
    using type = skills<Skill>;
};

template <typename... Skills>
struct flatten<skills<Skills...>> {
    using type = concat_t<typename flatten<Skills>::type...>;
};

template <typename Skill>
using flatten_t = typename flatten<Skill>::type;

// Detection of the optional members of a skill.
template <typename Skill>
concept has_family = requires { typename Skill::family; };

template <typename Skill>
concept has_needs = requires { typename Skill::needs; };

template <typename Skill, typename Self>
concept has_mixin = requires { typename Skill::template mixin<Self>; };

// A skill without accepts supports every value type.
template <typename Skill, typename T>
constexpr bool accepts_v = true;

template <typename Skill, typename T>
    requires requires { Skill::template accepts<T>; }
constexpr bool accepts_v<Skill, T> = Skill::template accepts<T>;

// Flat list of direct dependencies; empty for a skill without needs.
template <typename Skill>
struct needs_of {
    using type = skills<>;
};

template <has_needs Skill>
struct needs_of<Skill> {
    using type = flatten_t<typename Skill::needs>;
};

template <typename Skill>
using needs_of_t = typename needs_of<Skill>::type;

// Skills without a family never share one.
template <typename A, typename B>
concept same_family =
    has_family<A> && has_family<B>
    && std::is_same_v<typename A::family, typename B::family>;

// A skill clashes with another one if it is the same skill or a member of
// the same family.
template <typename A, typename B>
concept clashes = std::is_same_v<A, B> || same_family<A, B>;

template <typename Skill, typename List>
constexpr bool clashes_with_any_v = false;

template <typename Skill, typename... Skills>
constexpr bool clashes_with_any_v<Skill, skills<Skills...>> =
    (clashes<Skill, Skills> || ...);

// Dependency completion: takes dependencies from the front of Queue and
// appends those that do not clash with Result. Dependencies of an appended
// skill wait at the back of Queue. Skipped skills add nothing, so cyclic
// dependencies terminate.
template <typename Result, typename Queue>
struct complete;

template <typename Result>
struct complete<Result, skills<>> {
    using type = Result;
};

template <typename Result, typename Next, typename... Rest>
    requires clashes_with_any_v<Next, Result>
struct complete<Result, skills<Next, Rest...>> {
    using type = typename complete<Result, skills<Rest...>>::type;
};

template <typename Result, typename Next, typename... Rest>
struct complete<Result, skills<Next, Rest...>> {
    using type = typename complete<
        concat_t<Result, skills<Next>>,
        concat_t<skills<Rest...>, needs_of_t<Next>>>::type;
};

template <typename ExplicitList>
struct full_skills;

template <typename... Explicit>
struct full_skills<skills<Explicit...>> {
    using type = typename complete<
        skills<Explicit...>,
        concat_t<needs_of_t<Explicit>...>>::type;
};

// The full list of skills: the explicit list followed by the dependencies.
template <typename... Skills>
using full_skills_t = typename full_skills<flatten_t<skills<Skills...>>>::type;

} // namespace strong_detail

template <typename T, typename Tag, typename... Skills>
class strong;

namespace strong_detail {

template <typename S>
constexpr bool is_strong = false;

template <typename T, typename Tag, typename... Skills>
constexpr bool is_strong<strong<T, Tag, Skills...>> = true;

// Unions are class types too, so they are allowed alongside classes.
template <typename T>
concept valid_value_type =
    !std::is_const_v<T> && !std::is_volatile_v<T>
    && (std::is_arithmetic_v<T> || std::is_pointer_v<T>
        || ((std::is_class_v<T> || std::is_union_v<T>)
            && !std::is_abstract_v<T>));

// Inherits the mixin of every skill on the list. All mixins of built-in
// skills are empty, so the empty base optimization keeps the size unchanged.
template <typename Self, typename SkillList>
struct mixins;

template <typename Self, typename... Skills>
struct mixins<Self, skills<Skills...>>
    : public Skills::template mixin<Self>... {};

// Number of occurrences of Skill on the list.
template <typename Skill, typename... Skills>
constexpr int count_v = (0 + ... + std::is_same_v<Skill, Skills>);

// Whether a different skill on the list belongs to the family of Skill.
template <typename Skill, typename... Skills>
constexpr bool has_rival_v =
    ((same_family<Skill, Skills> && !std::is_same_v<Skill, Skills>) || ...);

// Correctness conditions of a strong type. The explicit list must not contain
// a skill twice nor two skills of one family; every skill on the full list
// must have a mixin and accept the value type.
template <typename T, typename Self, typename ExplicitList, typename FullList>
struct checks;

template <typename T, typename Self, typename... Explicit, typename... Full>
struct checks<T, Self, skills<Explicit...>, skills<Full...>> {
    static constexpr bool unique_skills =
        ((count_v<Explicit, Explicit...> == 1) && ...);
    static constexpr bool unique_families =
        (!has_rival_v<Explicit, Explicit...> && ...);
    static constexpr bool have_mixins = (has_mixin<Full, Self> && ...);
    static constexpr bool accepted    = (accepts_v<Full, T> && ...);
    static constexpr bool valid =
        valid_value_type<T> && unique_skills && unique_families && have_mixins
        && accepted;
};

template <typename T, typename Tag, typename... Skills>
using checks_t = checks<
    T,
    strong<T, Tag, Skills...>,
    flatten_t<skills<Skills...>>,
    full_skills_t<Skills...>>;

// An invalid strong type inherits no mixins, so that the only errors reported
// are the static assertions in strong.
template <typename T, typename Tag, typename... Skills>
using mixins_t = mixins<
    strong<T, Tag, Skills...>,
    std::conditional_t<
        checks_t<T, Tag, Skills...>::valid,
        full_skills_t<Skills...>,
        skills<>>>;

// Tag used by built-in skills to construct nested strong<strong<...>> values
// without weakening strong's public constructor constraint.
struct direct_init_tag {};

template <typename Target, typename Value>
constexpr Target construct_target(Value &&v);

template <typename S>
struct underlying;

template <typename T, typename Tag, typename... Skills>
struct underlying<strong<T, Tag, Skills...>> {
    using type = T;
};

// Checks whether a single skill belongs to family F.
// Reused by list_has_family_v and find_family.
template <typename Skill, typename F>
concept in_family =
    has_family<Skill> && std::is_same_v<typename Skill::family, F>;

// Checks whether a flattened/full skill list contains any skill in family F.
// Called by has_family_v on full_skills_t<Skills...>.
template <typename List, typename F>
inline constexpr bool list_has_family_v = false;

template <typename... Skills, typename F>
inline constexpr bool list_has_family_v<skills<Skills...>, F> =
    (in_family<Skills, F> || ...);

// Structural string wrapper so C++20 lets string literals (e.g. "m/s") be
// passed as template arguments to printable<"m/s">. CTAD deduces N from the
// literal's array size and copies the characters at compile time.
template <std::size_t N>
struct fixed_string {
    char data[N]{};

    constexpr fixed_string(const char (&str)[N]) {
        for (std::size_t i = 0; i < N; ++i) {
            data[i] = str[i];
        }
    }
};

// Equality predicate derived from a three-way comparator for ordered_with.
template <auto Cmp>
struct equal_from_cmp {
    template <typename T>
        requires requires(const T &a, const T &b) {
            { Cmp(a, b) == 0 } -> std::convertible_to<bool>;
        }
    constexpr bool operator()(const T &a, const T &b) const {
        return Cmp(a, b) == 0;
    }
};

// Generic functor wrapping std::hash<T> for the default hashable alias.
struct default_hasher {
    template <typename T>
        requires requires(const T &v) {
            { std::hash<T>{}(v) } -> std::convertible_to<std::size_t>;
        }
    constexpr std::size_t operator()(const T &v) const {
        return std::hash<T>{}(v);
    }
};

} // namespace strong_detail

template <typename S>
constexpr bool is_strong_v = strong_detail::is_strong<std::remove_cvref_t<S>>;

template <typename S>
    requires strong_detail::is_strong<S>
using underlying_t = typename strong_detail::underlying<S>::type;

// Public type trait: true iff S is a strong type whose full skill list
// (explicit skills + BFS dependencies) contains a skill in family F.
// Used by user code/tests and by std::hash<S> to enable hashing conditionally.
template <typename S, typename F>
inline constexpr bool has_family_v = false;

template <typename T, typename Tag, typename... Skills, typename F>
inline constexpr bool has_family_v<strong<T, Tag, Skills...>, F> =
    strong_detail::
        list_has_family_v<strong_detail::full_skills_t<Skills...>, F>;

// The only way for mixins to reach the stored value.
class skill_access {
  public:
    // Keeps the constness and value category of the argument.
    template <typename S>
        requires is_strong_v<S>
    static constexpr decltype(auto) get(S &&s) {
        return std::forward_like<S>(s.value_);
    }
};

template <typename T, typename Tag, typename... Skills>
class strong : public strong_detail::mixins_t<T, Tag, Skills...> {
    using checks = strong_detail::checks_t<T, Tag, Skills...>;

    static_assert(
        strong_detail::valid_value_type<T>,
        "strong: the value type must be an arithmetic type, a "
        "pointer or a non-abstract class type, without const or "
        "volatile"
    );
    static_assert(
        checks::unique_skills, "strong: a skill is listed more than once"
    );
    static_assert(
        checks::unique_families,
        "strong: two listed skills belong to the same family"
    );
    static_assert(
        checks::have_mixins,
        "strong: a skill does not define a mixin class template"
    );
    static_assert(
        checks::accepted, "strong: a skill does not accept the value type"
    );

  public:
    using value_type = T;
    using tag_type   = Tag;

    constexpr strong()
        requires std::default_initializable<T>
        : value_() {}

    // Values of other strong types are rejected; converting between strong
    // types is the job of the convertible_to skill.
    template <typename... Args>
        requires(sizeof...(Args) > 0) && std::constructible_from<T, Args...>
             && (!is_strong_v<Args> && ...)
    constexpr explicit strong(Args &&...args)
        : value_(std::forward<Args>(args)...) {}

  private:
    friend class skill_access;

    template <typename Target, typename Value>
    friend constexpr Target strong_detail::construct_target(Value &&);

    template <typename V>
        requires std::constructible_from<T, V>
    constexpr strong(strong_detail::direct_init_tag, V &&v)
        : value_(std::forward<V>(v)) {}

    T value_;
};

namespace strong_detail {

template <typename S>
using underlying_raw_t = typename underlying<std::remove_cvref_t<S>>::type;

template <typename Target, typename Arg>
concept target_constructible_from =
    std::constructible_from<Target, Arg>
    || (is_strong_v<Target>
        && std::constructible_from<underlying_raw_t<Target>, Arg>);

template <typename Target, typename Value>
constexpr Target construct_target(Value &&v) {
    if constexpr (std::same_as<std::remove_cvref_t<Value>, Target>) {
        return std::forward<Value>(v);
    }
    else if constexpr (
        is_strong_v<Target>
        && std::constructible_from<underlying_raw_t<Target>, Value>
    ) {
        return Target(direct_init_tag{}, std::forward<Value>(v));
    }
    else {
        return Target(std::forward<Value>(v));
    }
}

template <typename X>
struct unwrapped {
    using type = X;
};

template <typename X>
    requires is_strong_v<X>
struct unwrapped<X> {
    using type = underlying_raw_t<X>;
};

template <typename X>
using unwrapped_t = typename unwrapped<X>::type;

template <typename X>
constexpr const auto &unwrap(const X &x) {
    if constexpr (is_strong_v<X>) {
        return skill_access::get(x);
    }
    else {
        return x;
    }
}

} // namespace strong_detail

// Built-in skills.

struct readable {
    using family = ops::access;

    template <typename Self>
    struct mixin {
        constexpr const auto &value() const {
            return skill_access::get(static_cast<const Self &>(*this));
        }
    };
};

template <auto Op>
struct addable_with {
    using family = ops::addition;

    template <typename T>
    static constexpr bool accepts = requires(const T &a, const T &b) {
        Op(a, b);
        requires std::constructible_from<T, decltype(Op(a, b))>;
    };

    template <typename Self>
    struct mixin {
        friend constexpr Self operator+(const Self &a, const Self &b) {
            return strong_detail::construct_target<Self>(
                Op(skill_access::get(a), skill_access::get(b))
            );
        }

        constexpr Self &operator+=(const Self &rhs) {
            Self &self = static_cast<Self &>(*this);
            self       = self + rhs;
            return self;
        }
    };
};

using addable = addable_with<std::plus<>{}>;

template <typename Scalar>
struct scalable {
    using family = ops::scaling;

    template <typename T>
    static constexpr bool accepts = requires(const T &v, const Scalar &s) {
        v * s;
        v / s;
        requires std::constructible_from<T, decltype(v *s)>;
        requires std::constructible_from<T, decltype(v / s)>;
    };

    template <typename Self>
    struct mixin {
        friend constexpr Self operator*(const Self &a, const Scalar &s) {
            return strong_detail::construct_target<Self>(
                skill_access::get(a) * s
            );
        }

        // Both a * s and s * a compute va * s per specification.
        friend constexpr Self operator*(const Scalar &s, const Self &a) {
            return a * s;
        }

        friend constexpr Self operator/(const Self &a, const Scalar &s) {
            return strong_detail::construct_target<Self>(
                skill_access::get(a) / s
            );
        }

        constexpr Self &operator*=(const Scalar &s) {
            Self &self = static_cast<Self &>(*this);
            self       = self * s;
            return self;
        }

        constexpr Self &operator/=(const Scalar &s) {
            Self &self = static_cast<Self &>(*this);
            self       = self / s;
            return self;
        }
    };
};

template <auto Eq>
struct equality_with {
    using family = ops::equality;

    template <typename T>
    static constexpr bool accepts = requires(const T &a, const T &b) {
        { Eq(a, b) } -> std::convertible_to<bool>;
    };

    template <typename Self>
    struct mixin {
        friend constexpr bool operator==(const Self &a, const Self &b) {
            return static_cast<bool>(
                Eq(skill_access::get(a), skill_access::get(b))
            );
        }
    };
};

using equality = equality_with<std::equal_to<>{}>;

template <auto Cmp>
struct ordered_with {
    using family = ops::ordering;
    using needs  = equality_with<strong_detail::equal_from_cmp<Cmp>{}>;

    template <typename T>
    static constexpr bool accepts = requires(const T &a, const T &b) {
        { Cmp(a, b) == 0 } -> std::convertible_to<bool>;
        { Cmp(a, b) < 0 } -> std::convertible_to<bool>;
    };

    template <typename Self>
    struct mixin {
        friend constexpr auto operator<=>(const Self &a, const Self &b) {
            return Cmp(skill_access::get(a), skill_access::get(b));
        }
    };
};

using ordered = ordered_with<std::compare_three_way{}>;

template <strong_detail::fixed_string Suffix = "">
struct printable {
    using family = ops::printing;

    template <typename T>
    static constexpr bool accepts = requires(std::ostream &os, const T &v) {
        { os << v } -> std::convertible_to<std::ostream &>;
    };

    template <typename Self>
    struct mixin {
        friend std::ostream &operator<<(std::ostream &os, const Self &a) {
            return os << skill_access::get(a) << Suffix.data;
        }
    };
};

template <typename Target, auto Conv = std::identity{}>
struct convertible_to {
    template <typename T>
    static constexpr bool accepts = requires(const T &v) {
        Conv(v);
        requires strong_detail::
            target_constructible_from<Target, decltype(Conv(v))>;
    };

    template <typename Self>
    struct mixin {
        constexpr explicit operator Target() const {
            const auto &self = static_cast<const Self &>(*this);
            return strong_detail::construct_target<Target>(
                Conv(skill_access::get(self))
            );
        }
    };
};

template <typename Other, typename Result, auto Op = std::divides<>{}>
struct divisible_by {
    template <typename T>
    static constexpr bool accepts =
        requires(const T &a, const strong_detail::unwrapped_t<Other> &o) {
            Op(a, o);
            requires strong_detail::
                target_constructible_from<Result, decltype(Op(a, o))>;
        };

    template <typename Self>
    struct mixin {
        friend constexpr Result operator/(const Self &a, const Other &o) {
            return strong_detail::construct_target<Result>(
                Op(skill_access::get(a), strong_detail::unwrap(o))
            );
        }
    };
};

template <auto H>
struct hashable_with {
    using family = ops::hashing;
    using needs  = equality;

    template <typename T>
    static constexpr bool accepts = requires(const T &v) {
        { H(v) } -> std::convertible_to<std::size_t>;
    };

    // Hashing runs via std::hash<S> so strong gains no extra public members.
    template <typename Self>
    struct mixin {};
};

using hashable = hashable_with<strong_detail::default_hasher{}>;

namespace strong_detail {

template <typename List, typename F>
struct find_family;

template <typename First, typename... Rest, typename F>
    requires in_family<First, F>
struct find_family<skills<First, Rest...>, F> {
    using type = First;
};

template <typename First, typename... Rest, typename F>
struct find_family<skills<First, Rest...>, F> {
    using type = typename find_family<skills<Rest...>, F>::type;
};

template <typename Skill>
struct hash_runner;

template <auto H>
struct hash_runner<hashable_with<H>> {
    template <typename T>
    static constexpr std::size_t call(const T &v) {
        return static_cast<std::size_t>(H(v));
    }
};

template <typename Skill>
inline constexpr bool is_hashable_with_v = false;

template <auto H>
inline constexpr bool is_hashable_with_v<hashable_with<H>> = true;

template <typename S>
struct strong_hash_skill;

template <typename T, typename Tag, typename... Skills>
struct strong_hash_skill<strong<T, Tag, Skills...>> {
    using type =
        typename find_family<full_skills_t<Skills...>, ops::hashing>::type;
};

// Activates std::hash<S> only for built-in hashable_with, so custom user
// skills in ops::hashing can provide their own std::hash without clashing.
template <typename S>
concept has_builtin_hash =
    is_strong<S> && has_family_v<S, ops::hashing>
    && is_hashable_with_v<typename strong_hash_skill<S>::type>;

} // namespace strong_detail

namespace std {

template <typename S>
    requires strong_detail::has_builtin_hash<S>
struct hash<S> {
    constexpr std::size_t operator()(const S &s) const {
        using hash_skill = typename strong_detail::strong_hash_skill<S>::type;
        return strong_detail::hash_runner<hash_skill>::call(
            skill_access::get(s)
        );
    }
};

} // namespace std

#endif // STRONG_H
