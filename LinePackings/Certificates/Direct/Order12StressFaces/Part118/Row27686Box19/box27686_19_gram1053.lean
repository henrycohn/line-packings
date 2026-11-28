module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1052_left.bind (run row27686Orientation.signs 5 0x32709830a27380737031))).map Grid.toRows)
private def box27686_19_gram1053_run0 : Option (Grid 12) := box27686_19_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1053_run0_eq : (box27686_19_gram1052_left.bind (run row27686Orientation.signs 5 0x32709830a27380737031)) = box27686_19_gram1053_run0 := by decide +kernel

private theorem box27686_19_gram1053_run : box27686_19_gram1052_left.bind (run row27686Orientation.signs 5 0x32709830a27380737031) = box27686_19_gram1053_run0 :=
  box27686_19_gram1053_run0_eq

private def box27686_19_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1053_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram1053_left : Option (Grid 12) := box27686_19_gram1053_leftRows.map Grid.ofRows
private theorem box27686_19_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1053_run0 0 0 1 10 (104195473702612) false = box27686_19_gram1053_left := by decide +kernel

private def box27686_19_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1053_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram1053_right : Option (Grid 12) := box27686_19_gram1053_rightRows.map Grid.ofRows
private theorem box27686_19_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1053_run0 0 0 1 10 (104195473702612) true = box27686_19_gram1053_right := by decide +kernel

private def box27686_19_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1053_left.bind (run row27686Orientation.signs 14 0x9840954184a0914354714031849043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1054_run0 : Option (Grid 12) := box27686_19_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1054_run0_eq : (box27686_19_gram1053_left.bind (run row27686Orientation.signs 14 0x9840954184a0914354714031849043a7a073807387a175a1a471a371)) = box27686_19_gram1054_run0 := by decide +kernel

private theorem box27686_19_gram1054_run : box27686_19_gram1053_left.bind (run row27686Orientation.signs 14 0x9840954184a0914354714031849043a7a073807387a175a1a471a371) = box27686_19_gram1054_run0 :=
  box27686_19_gram1054_run0_eq

private def box27686_19_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1054_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1054_left : Option (Grid 12) := box27686_19_gram1054_leftRows.map Grid.ofRows
private theorem box27686_19_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1054_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1054_left := by decide +kernel

private def box27686_19_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1054_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1054_right : Option (Grid 12) := box27686_19_gram1054_rightRows.map Grid.ofRows
private theorem box27686_19_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1054_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1054_right := by decide +kernel

private def box27686_19_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1054_left.bind (run row27686Orientation.signs 32 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a181939174b7939783817387a1b398819392a0917497838173647287a1a27142a0a9409840819381732173403184a0849032709174a9839783a073a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1055_run0 : Option (Grid 12) := box27686_19_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1055_run0_eq : (box27686_19_gram1054_left.bind (run row27686Orientation.signs 32 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a181939174b7939783817387a1b398819392a0917497838173647287a1a27142a0a9409840819381732173403184a0849032709174a9839783a073a072a37143717031)) = box27686_19_gram1055_run0 := by decide +kernel

private def box27686_19_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1055_run0.bind (run row27686Orientation.signs 32 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a18193))).map Grid.toRows)
private def box27686_19_gram1055_run32 : Option (Grid 12) := box27686_19_gram1055_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1055_run32_eq : (box27686_19_gram1055_run0.bind (run row27686Orientation.signs 32 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a18193)) = box27686_19_gram1055_run32 := by decide +kernel

private def box27686_19_gram1055_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1055_run32.bind (run row27686Orientation.signs 2 0xb1979174))).map Grid.toRows)
private def box27686_19_gram1055_run64 : Option (Grid 12) := box27686_19_gram1055_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1055_run64_eq : (box27686_19_gram1055_run32.bind (run row27686Orientation.signs 2 0xb1979174)) = box27686_19_gram1055_run64 := by decide +kernel

private theorem box27686_19_gram1055_run : box27686_19_gram1054_left.bind (run row27686Orientation.signs 66 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a181939174b7939783817387a1b398819392a0917497838173647287a1a27142a0a9409840819381732173403184a0849032709174a9839783a073a072a37143717031) = box27686_19_gram1055_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a181939174b7939783817387a1b398819392a0917497838173647287a1a27142a0a9409840819381732173403184a0849032709174a9839783a073a072a37143717031 box27686_19_gram1055_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a18193 box27686_19_gram1055_run32_eq (box27686_19_gram1055_run64_eq))

private def box27686_19_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1055_run64 0 0 1 7 (-41075781838307) false).map Grid.toRows)
private def box27686_19_gram1055_left : Option (Grid 12) := box27686_19_gram1055_leftRows.map Grid.ofRows
private theorem box27686_19_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1055_run64 0 0 1 7 (-41075781838307) false = box27686_19_gram1055_left := by decide +kernel

private def box27686_19_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1055_run64 0 0 1 7 (-41075781838307) true).map Grid.toRows)
private def box27686_19_gram1055_right : Option (Grid 12) := box27686_19_gram1055_rightRows.map Grid.ofRows
private theorem box27686_19_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1055_run64 0 0 1 7 (-41075781838307) true = box27686_19_gram1055_right := by decide +kernel

private def box27686_19_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1055_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281527182a021a0b198b597b297b1979574917481939783827391738173a07398439143b792a07287a175a1b781957184715471a3714371a2713271973187317031))).map Grid.toRows)
private def box27686_19_gram1056_run0 : Option (Grid 12) := box27686_19_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1056_run0_eq : (box27686_19_gram1055_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281527182a021a0b198b597b297b1979574917481939783827391738173a07398439143b792a07287a175a1b781957184715471a3714371a2713271973187317031)) = box27686_19_gram1056_run0 := by decide +kernel

private def box27686_19_gram1056_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1056_run0.bind (run row27686Orientation.signs 4 0x52b6b265b562b281))).map Grid.toRows)
private def box27686_19_gram1056_run32 : Option (Grid 12) := box27686_19_gram1056_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1056_run32_eq : (box27686_19_gram1056_run0.bind (run row27686Orientation.signs 4 0x52b6b265b562b281)) = box27686_19_gram1056_run32 := by decide +kernel

private theorem box27686_19_gram1056_run : box27686_19_gram1055_left.bind (run row27686Orientation.signs 36 0x52b6b265b562b281527182a021a0b198b597b297b1979574917481939783827391738173a07398439143b792a07287a175a1b781957184715471a3714371a2713271973187317031) = box27686_19_gram1056_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b562b281527182a021a0b198b597b297b1979574917481939783827391738173a07398439143b792a07287a175a1b781957184715471a3714371a2713271973187317031 box27686_19_gram1056_run0_eq (box27686_19_gram1056_run32_eq)

def box27686_19_gram1056 : Tree 12 := .close 36 0x52b6b265b562b281527182a021a0b198b597b297b1979574917481939783827391738173a07398439143b792a07287a175a1b781957184715471a3714371a2713271973187317031
private theorem box27686_19_gram1056_checked : box27686_19_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1055_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1056_run (by decide +kernel)

private def box27686_19_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1055_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a2718541973184a092a042a021a063703270a940864084938193a98352738173a0738073645391436372a072607287a175a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1057_run0 : Option (Grid 12) := box27686_19_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1057_run0_eq : (box27686_19_gram1055_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a2718541973184a092a042a021a063703270a940864084938193a98352738173a0738073645391436372a072607287a175a1a4715471a371637153714371a2717031)) = box27686_19_gram1057_run0 := by decide +kernel

private def box27686_19_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1057_run0.bind (run row27686Orientation.signs 19 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a271))).map Grid.toRows)
private def box27686_19_gram1057_run32 : Option (Grid 12) := box27686_19_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1057_run32_eq : (box27686_19_gram1057_run0.bind (run row27686Orientation.signs 19 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a271)) = box27686_19_gram1057_run32 := by decide +kernel

private theorem box27686_19_gram1057_run : box27686_19_gram1055_right.bind (run row27686Orientation.signs 51 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a2718541973184a092a042a021a063703270a940864084938193a98352738173a0738073645391436372a072607287a175a1a4715471a371637153714371a2717031) = box27686_19_gram1057_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a2718541973184a092a042a021a063703270a940864084938193a98352738173a0738073645391436372a072607287a175a1a4715471a371637153714371a2717031 box27686_19_gram1057_run0_eq (box27686_19_gram1057_run32_eq)

def box27686_19_gram1057 : Tree 12 := .close 51 0x64a06490a68096806480a620861086b960a996b861a5a685a65398439672647263528571a2718541973184a092a042a021a063703270a940864084938193a98352738173a0738073645391436372a072607287a175a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1057_checked : box27686_19_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1055_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1057_run (by decide +kernel)

def box27686_19_gram1055 : Tree 12 := .split 66 0xb19791748193978391738173b792769287a1b7819731b184917481939783817387a1917481939783b18387a18490917497838173807387a1819391749783817387a181939174b7939783817387a1b398819392a0917497838173647287a1a27142a0a9409840819381732173403184a0849032709174a9839783a073a072a37143717031 1 7 (-41075781838307) box27686_19_gram1056 box27686_19_gram1057
private theorem box27686_19_gram1055_checked : box27686_19_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1054_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1055_run box27686_19_gram1055_left_eq box27686_19_gram1055_right_eq box27686_19_gram1056_checked box27686_19_gram1057_checked

private def box27686_19_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1054_right.bind (run row27686Orientation.signs 32 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1b781a27192a021a0b793b1939783b1838173a27142a021a0b398a94098409143a271403184a0849043a7a9832173a07380739753a072a3715371437187317031))).map Grid.toRows)
private def box27686_19_gram1058_run0 : Option (Grid 12) := box27686_19_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1058_run0_eq : (box27686_19_gram1054_right.bind (run row27686Orientation.signs 32 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1b781a27192a021a0b793b1939783b1838173a27142a021a0b398a94098409143a271403184a0849043a7a9832173a07380739753a072a3715371437187317031)) = box27686_19_gram1058_run0 := by decide +kernel

private def box27686_19_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1058_run0.bind (run row27686Orientation.signs 13 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1))).map Grid.toRows)
private def box27686_19_gram1058_run32 : Option (Grid 12) := box27686_19_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1058_run32_eq : (box27686_19_gram1058_run0.bind (run row27686Orientation.signs 13 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1)) = box27686_19_gram1058_run32 := by decide +kernel

private theorem box27686_19_gram1058_run : box27686_19_gram1054_right.bind (run row27686Orientation.signs 45 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1b781a27192a021a0b793b1939783b1838173a27142a021a0b398a94098409143a271403184a0849043a7a9832173a07380739753a072a3715371437187317031) = box27686_19_gram1058_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1b781a27192a021a0b793b1939783b1838173a27142a021a0b398a94098409143a271403184a0849043a7a9832173a07380739753a072a3715371437187317031 box27686_19_gram1058_run0_eq (box27686_19_gram1058_run32_eq)

private def box27686_19_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1058_run32 0 0 1 7 (-41075781838307) false).map Grid.toRows)
private def box27686_19_gram1058_left : Option (Grid 12) := box27686_19_gram1058_leftRows.map Grid.ofRows
private theorem box27686_19_gram1058_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1058_run32 0 0 1 7 (-41075781838307) false = box27686_19_gram1058_left := by decide +kernel

private def box27686_19_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1058_run32 0 0 1 7 (-41075781838307) true).map Grid.toRows)
private def box27686_19_gram1058_right : Option (Grid 12) := box27686_19_gram1058_rightRows.map Grid.ofRows
private theorem box27686_19_gram1058_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1058_run32 0 0 1 7 (-41075781838307) true = box27686_19_gram1058_right := by decide +kernel

private def box27686_19_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1058_left.bind (run row27686Orientation.signs 32 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940b198b597b197917484938193a98397838173a07397539843954391439043b792a07287a175a1b7819571a47184715471a37153714371a2713271974187317031))).map Grid.toRows)
private def box27686_19_gram1059_run0 : Option (Grid 12) := box27686_19_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1059_run0_eq : (box27686_19_gram1058_left.bind (run row27686Orientation.signs 32 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940b198b597b197917484938193a98397838173a07397539843954391439043b792a07287a175a1b7819571a47184715471a37153714371a2713271974187317031)) = box27686_19_gram1059_run0 := by decide +kernel

private def box27686_19_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1059_run0.bind (run row27686Orientation.signs 26 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940))).map Grid.toRows)
private def box27686_19_gram1059_run32 : Option (Grid 12) := box27686_19_gram1059_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1059_run32_eq : (box27686_19_gram1059_run0.bind (run row27686Orientation.signs 26 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940)) = box27686_19_gram1059_run32 := by decide +kernel

private theorem box27686_19_gram1059_run : box27686_19_gram1058_left.bind (run row27686Orientation.signs 58 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940b198b597b197917484938193a98397838173a07397539843954391439043b792a07287a175a1b7819571a47184715471a37153714371a2713271974187317031) = box27686_19_gram1059_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940b198b597b197917484938193a98397838173a07397539843954391439043b792a07287a175a1b7819571a47184715471a37153714371a2713271974187317031 box27686_19_gram1059_run0_eq (box27686_19_gram1059_run32_eq)

def box27686_19_gram1059 : Tree 12 := .close 58 0x21b8b197b785b175b26591748193978382738173b792b56287a152a1b28185718271527185419731873192a082a021a03270a940b198b597b197917484938193a98397838173a07397539843954391439043b792a07287a175a1b7819571a47184715471a37153714371a2713271974187317031
private theorem box27686_19_gram1059_checked : box27686_19_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1058_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1059_run (by decide +kernel)

private def box27686_19_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1058_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861759843769296726152a27152719731403184a092a021a0a940864043a7a6758193a983a07380736453914390437692a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1060_run0 : Option (Grid 12) := box27686_19_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1060_run0_eq : (box27686_19_gram1058_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861759843769296726152a27152719731403184a092a021a0a940864043a7a6758193a983a07380736453914390437692a072607275a1a4715471a371637153714371a2717031)) = box27686_19_gram1060_run0 := by decide +kernel

private def box27686_19_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1060_run0.bind (run row27686Orientation.signs 13 0x64a06490a68096806480a620861086b960a996b8617598437692))).map Grid.toRows)
private def box27686_19_gram1060_run32 : Option (Grid 12) := box27686_19_gram1060_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1060_run32_eq : (box27686_19_gram1060_run0.bind (run row27686Orientation.signs 13 0x64a06490a68096806480a620861086b960a996b8617598437692)) = box27686_19_gram1060_run32 := by decide +kernel

private theorem box27686_19_gram1060_run : box27686_19_gram1058_right.bind (run row27686Orientation.signs 45 0x64a06490a68096806480a620861086b960a996b861759843769296726152a27152719731403184a092a021a0a940864043a7a6758193a983a07380736453914390437692a072607275a1a4715471a371637153714371a2717031) = box27686_19_gram1060_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x64a06490a68096806480a620861086b960a996b861759843769296726152a27152719731403184a092a021a0a940864043a7a6758193a983a07380736453914390437692a072607275a1a4715471a371637153714371a2717031 box27686_19_gram1060_run0_eq (box27686_19_gram1060_run32_eq)

def box27686_19_gram1060 : Tree 12 := .close 45 0x64a06490a68096806480a620861086b960a996b861759843769296726152a27152719731403184a092a021a0a940864043a7a6758193a983a07380736453914390437692a072607275a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1060_checked : box27686_19_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1058_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1060_run (by decide +kernel)

def box27686_19_gram1058 : Tree 12 := .split 45 0xb1979783b7926472637287a1b78192a0b19797838173b79287a1b781a27192a021a0b793b1939783b1838173a27142a021a0b398a94098409143a271403184a0849043a7a9832173a07380739753a072a3715371437187317031 1 7 (-41075781838307) box27686_19_gram1059 box27686_19_gram1060
private theorem box27686_19_gram1058_checked : box27686_19_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1054_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1058_run box27686_19_gram1058_left_eq box27686_19_gram1058_right_eq box27686_19_gram1059_checked box27686_19_gram1060_checked

def box27686_19_gram1054 : Tree 12 := .split 14 0x9840954184a0914354714031849043a7a073807387a175a1a471a371 3 7 (106379365111458) box27686_19_gram1055 box27686_19_gram1058
private theorem box27686_19_gram1054_checked : box27686_19_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1053_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1054_run box27686_19_gram1054_left_eq box27686_19_gram1054_right_eq box27686_19_gram1055_checked box27686_19_gram1058_checked

private def box27686_19_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1053_right.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1061_run0 : Option (Grid 12) := box27686_19_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1061_run0_eq : (box27686_19_gram1053_right.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a1a471a371)) = box27686_19_gram1061_run0 := by decide +kernel

private theorem box27686_19_gram1061_run : box27686_19_gram1053_right.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a1a471a371) = box27686_19_gram1061_run0 :=
  box27686_19_gram1061_run0_eq

private def box27686_19_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1061_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1061_left : Option (Grid 12) := box27686_19_gram1061_leftRows.map Grid.ofRows
private theorem box27686_19_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1061_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1061_left := by decide +kernel

private def box27686_19_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1061_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1061_right : Option (Grid 12) := box27686_19_gram1061_rightRows.map Grid.ofRows
private theorem box27686_19_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1061_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1061_right := by decide +kernel

private def box27686_19_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1061_left.bind (run row27686Orientation.signs 23 0x63727692647284a092a0a94021309783a271403142a03270213043a732a787a3a983a0738073a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1062_run0 : Option (Grid 12) := box27686_19_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1062_run0_eq : (box27686_19_gram1061_left.bind (run row27686Orientation.signs 23 0x63727692647284a092a0a94021309783a271403142a03270213043a732a787a3a983a0738073a072a37143717031)) = box27686_19_gram1062_run0 := by decide +kernel

private theorem box27686_19_gram1062_run : box27686_19_gram1061_left.bind (run row27686Orientation.signs 23 0x63727692647284a092a0a94021309783a271403142a03270213043a732a787a3a983a0738073a072a37143717031) = box27686_19_gram1062_run0 :=
  box27686_19_gram1062_run0_eq

private def box27686_19_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1062_run0 0 0 1 7 (-41075781838307) false).map Grid.toRows)
private def box27686_19_gram1062_left : Option (Grid 12) := box27686_19_gram1062_leftRows.map Grid.ofRows
private theorem box27686_19_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1062_run0 0 0 1 7 (-41075781838307) false = box27686_19_gram1062_left := by decide +kernel

private def box27686_19_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1062_run0 0 0 1 7 (-41075781838307) true).map Grid.toRows)
private def box27686_19_gram1062_right : Option (Grid 12) := box27686_19_gram1062_rightRows.map Grid.ofRows
private theorem box27686_19_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1062_run0 0 0 1 7 (-41075781838307) true = box27686_19_gram1062_right := by decide +kernel

private def box27686_19_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1062_left.bind (run row27686Orientation.signs 32 0x864264714271826186217621648086b996b861a58493867382738073a6539843769296726472635287a1973184a092a042a021a03270a94042a732a78193a9835273a073807391439043607275a1a471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1063_run0 : Option (Grid 12) := box27686_19_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1063_run0_eq : (box27686_19_gram1062_left.bind (run row27686Orientation.signs 32 0x864264714271826186217621648086b996b861a58493867382738073a6539843769296726472635287a1973184a092a042a021a03270a94042a732a78193a9835273a073807391439043607275a1a471a371637153714371a2717031)) = box27686_19_gram1063_run0 := by decide +kernel

private def box27686_19_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1063_run0.bind (run row27686Orientation.signs 14 0x864264714271826186217621648086b996b861a58493867382738073))).map Grid.toRows)
private def box27686_19_gram1063_run32 : Option (Grid 12) := box27686_19_gram1063_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1063_run32_eq : (box27686_19_gram1063_run0.bind (run row27686Orientation.signs 14 0x864264714271826186217621648086b996b861a58493867382738073)) = box27686_19_gram1063_run32 := by decide +kernel

private theorem box27686_19_gram1063_run : box27686_19_gram1062_left.bind (run row27686Orientation.signs 46 0x864264714271826186217621648086b996b861a58493867382738073a6539843769296726472635287a1973184a092a042a021a03270a94042a732a78193a9835273a073807391439043607275a1a471a371637153714371a2717031) = box27686_19_gram1063_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x864264714271826186217621648086b996b861a58493867382738073a6539843769296726472635287a1973184a092a042a021a03270a94042a732a78193a9835273a073807391439043607275a1a471a371637153714371a2717031 box27686_19_gram1063_run0_eq (box27686_19_gram1063_run32_eq)

def box27686_19_gram1063 : Tree 12 := .close 46 0x864264714271826186217621648086b996b861a58493867382738073a6539843769296726472635287a1973184a092a042a021a03270a94042a732a78193a9835273a073807391439043607275a1a471a371637153714371a2717031
private theorem box27686_19_gram1063_checked : box27686_19_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1062_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1063_run (by decide +kernel)

private def box27686_19_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1062_right.bind (run row27686Orientation.signs 32 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a65398439672635252a15371a271973184a092a032708640213043a732a721a787a384938193a9835273a073807364539143a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1064_run0 : Option (Grid 12) := box27686_19_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1064_run0_eq : (box27686_19_gram1062_right.bind (run row27686Orientation.signs 32 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a65398439672635252a15371a271973184a092a032708640213043a732a721a787a384938193a9835273a073807364539143a072607275a1a4715471a371637153714371a2717031)) = box27686_19_gram1064_run0 := by decide +kernel

private def box27686_19_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1064_run0.bind (run row27686Orientation.signs 20 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a653984396726352))).map Grid.toRows)
private def box27686_19_gram1064_run32 : Option (Grid 12) := box27686_19_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1064_run32_eq : (box27686_19_gram1064_run0.bind (run row27686Orientation.signs 20 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a653984396726352)) = box27686_19_gram1064_run32 := by decide +kernel

private theorem box27686_19_gram1064_run : box27686_19_gram1062_right.bind (run row27686Orientation.signs 52 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a65398439672635252a15371a271973184a092a032708640213043a732a721a787a384938193a9835273a073807364539143a072607275a1a4715471a371637153714371a2717031) = box27686_19_gram1064_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a65398439672635252a15371a271973184a092a032708640213043a732a721a787a384938193a9835273a073807364539143a072607275a1a4715471a371637153714371a2717031 box27686_19_gram1064_run0_eq (box27686_19_gram1064_run32_eq)

def box27686_19_gram1064 : Tree 12 := .close 52 0x8053856252a18671857152718261762182a02130861086b996b821a761a58073a65398439672635252a15371a271973184a092a032708640213043a732a721a787a384938193a9835273a073807364539143a072607275a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1064_checked : box27686_19_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1062_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1064_run (by decide +kernel)

def box27686_19_gram1062 : Tree 12 := .split 23 0x63727692647284a092a0a94021309783a271403142a03270213043a732a787a3a983a0738073a072a37143717031 1 7 (-41075781838307) box27686_19_gram1063 box27686_19_gram1064
private theorem box27686_19_gram1062_checked : box27686_19_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1061_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1062_run box27686_19_gram1062_left_eq box27686_19_gram1062_right_eq box27686_19_gram1063_checked box27686_19_gram1064_checked

private def box27686_19_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1061_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b861a5a621862182a0984061a5a6537653635252a19571a271954184a021306320849352739143403160213270213043a732a79783a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1065_run0 : Option (Grid 12) := box27686_19_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1065_run0_eq : (box27686_19_gram1061_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762196b861a5a621862182a0984061a5a6537653635252a19571a271954184a021306320849352739143403160213270213043a732a79783a0738073a0726072a371537143717031)) = box27686_19_gram1065_run0 := by decide +kernel

private def box27686_19_gram1065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1065_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762196b861a5a621))).map Grid.toRows)
private def box27686_19_gram1065_run32 : Option (Grid 12) := box27686_19_gram1065_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1065_run32_eq : (box27686_19_gram1065_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762196b861a5a621)) = box27686_19_gram1065_run32 := by decide +kernel

private theorem box27686_19_gram1065_run : box27686_19_gram1061_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967563758671762196b861a5a621862182a0984061a5a6537653635252a19571a271954184a021306320849352739143403160213270213043a732a79783a0738073a0726072a371537143717031) = box27686_19_gram1065_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967563758671762196b861a5a621862182a0984061a5a6537653635252a19571a271954184a021306320849352739143403160213270213043a732a79783a0738073a0726072a371537143717031 box27686_19_gram1065_run0_eq (box27686_19_gram1065_run32_eq)

def box27686_19_gram1065 : Tree 12 := .close 43 0x63b996b8b39898b6967563758671762196b861a5a621862182a0984061a5a6537653635252a19571a271954184a021306320849352739143403160213270213043a732a79783a0738073a0726072a371537143717031
private theorem box27686_19_gram1065_checked : box27686_19_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1061_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1065_run (by decide +kernel)

def box27686_19_gram1061 : Tree 12 := .split 12 0x984084a054714031849043a7a073807387a175a1a471a371 3 7 (106379365111458) box27686_19_gram1062 box27686_19_gram1065
private theorem box27686_19_gram1061_checked : box27686_19_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1053_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1061_run box27686_19_gram1061_left_eq box27686_19_gram1061_right_eq box27686_19_gram1062_checked box27686_19_gram1065_checked

def box27686_19_gram1053 : Tree 12 := .split 5 0x32709830a27380737031 1 10 (104195473702612) box27686_19_gram1054 box27686_19_gram1061
theorem box27686_19_gram1053_checked : box27686_19_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1052_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1053_run box27686_19_gram1053_left_eq box27686_19_gram1053_right_eq box27686_19_gram1054_checked box27686_19_gram1061_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
