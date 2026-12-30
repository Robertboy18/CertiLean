/- Released under the Apache 2.0 license as described in the file LICENSE. -/

namespace CertiLeanTest.OnlyVoid

/-- The only formal parameter of this ordinary function is the IO token. -/
@[noinline] def read : BaseIO UInt64 := pure 10

end CertiLeanTest.OnlyVoid
