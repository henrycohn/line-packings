module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_9_gram47_run : box30300_9_gram46_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram46_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram46_left

private def box30300_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_left 0 0 4 5 (103149883684098) false).map Grid.toRows)
private def box30300_9_gram47_left : Option (Grid 12) := box30300_9_gram47_leftRows.map Grid.ofRows
private theorem box30300_9_gram47_left_eq : splitChild? row30300Orientation.signs box30300_9_gram46_left 0 0 4 5 (103149883684098) false = box30300_9_gram47_left := by decide +kernel

private def box30300_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_left 0 0 4 5 (103149883684098) true).map Grid.toRows)
private def box30300_9_gram47_right : Option (Grid 12) := box30300_9_gram47_rightRows.map Grid.ofRows
private theorem box30300_9_gram47_right_eq : splitChild? row30300Orientation.signs box30300_9_gram46_left 0 0 4 5 (103149883684098) true = box30300_9_gram47_right := by decide +kernel

private def box30300_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram47_left.bind (run row30300Orientation.signs 18 0x53a85398a361936193b8a6b1b361312021656194986496549651b1942194856491546154))).map Grid.toRows)
private def box30300_9_gram48_run0 : Option (Grid 12) := box30300_9_gram48_run0Rows.map Grid.ofRows
private theorem box30300_9_gram48_run0_eq : (box30300_9_gram47_left.bind (run row30300Orientation.signs 18 0x53a85398a361936193b8a6b1b361312021656194986496549651b1942194856491546154)) = box30300_9_gram48_run0 := by decide +kernel

private theorem box30300_9_gram48_run : box30300_9_gram47_left.bind (run row30300Orientation.signs 18 0x53a85398a361936193b8a6b1b361312021656194986496549651b1942194856491546154) = box30300_9_gram48_run0 :=
  box30300_9_gram48_run0_eq

private def box30300_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram48_run0 0 0 5 6 (75180541847744) false).map Grid.toRows)
private def box30300_9_gram48_left : Option (Grid 12) := box30300_9_gram48_leftRows.map Grid.ofRows
private theorem box30300_9_gram48_left_eq : splitChild? row30300Orientation.signs box30300_9_gram48_run0 0 0 5 6 (75180541847744) false = box30300_9_gram48_left := by decide +kernel

private def box30300_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram48_run0 0 0 5 6 (75180541847744) true).map Grid.toRows)
private def box30300_9_gram48_right : Option (Grid 12) := box30300_9_gram48_rightRows.map Grid.ofRows
private theorem box30300_9_gram48_right_eq : splitChild? row30300Orientation.signs box30300_9_gram48_run0 0 0 5 6 (75180541847744) true = box30300_9_gram48_right := by decide +kernel

private def box30300_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram48_left.bind (run row30300Orientation.signs 32 0x62838263825353626352321053a8a3b7638531655362ba61b361321053a8a195a98563853165b194a954a961a3615361312053a8b496a685a3658265b1653165216561949864856496545361))).map Grid.toRows)
private def box30300_9_gram49_run0 : Option (Grid 12) := box30300_9_gram49_run0Rows.map Grid.ofRows
private theorem box30300_9_gram49_run0_eq : (box30300_9_gram48_left.bind (run row30300Orientation.signs 32 0x62838263825353626352321053a8a3b7638531655362ba61b361321053a8a195a98563853165b194a954a961a3615361312053a8b496a685a3658265b1653165216561949864856496545361)) = box30300_9_gram49_run0 := by decide +kernel

private def box30300_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram49_run0.bind (run row30300Orientation.signs 6 0x628382638253536263523210))).map Grid.toRows)
private def box30300_9_gram49_run32 : Option (Grid 12) := box30300_9_gram49_run32Rows.map Grid.ofRows
private theorem box30300_9_gram49_run32_eq : (box30300_9_gram49_run0.bind (run row30300Orientation.signs 6 0x628382638253536263523210)) = box30300_9_gram49_run32 := by decide +kernel

private theorem box30300_9_gram49_run : box30300_9_gram48_left.bind (run row30300Orientation.signs 38 0x62838263825353626352321053a8a3b7638531655362ba61b361321053a8a195a98563853165b194a954a961a3615361312053a8b496a685a3658265b1653165216561949864856496545361) = box30300_9_gram49_run32 :=
  run_from_eq row30300Orientation.signs 32 6 0x62838263825353626352321053a8a3b7638531655362ba61b361321053a8a195a98563853165b194a954a961a3615361312053a8b496a685a3658265b1653165216561949864856496545361 box30300_9_gram49_run0_eq (box30300_9_gram49_run32_eq)

def box30300_9_gram49 : Tree 12 := .close 38 0x62838263825353626352321053a8a3b7638531655362ba61b361321053a8a195a98563853165b194a954a961a3615361312053a8b496a685a3658265b1653165216561949864856496545361
private theorem box30300_9_gram49_checked : box30300_9_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram49_run (by decide +kernel)

private def box30300_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram48_right.bind (run row30300Orientation.signs 32 0x743272a4743272a4743272a4b3a7a36543825362ba61321043653165a94253a872b6a365b265a25453613120b598b298a6857465826542652165619498648564a6549654))).map Grid.toRows)
private def box30300_9_gram50_run0 : Option (Grid 12) := box30300_9_gram50_run0Rows.map Grid.ofRows
private theorem box30300_9_gram50_run0_eq : (box30300_9_gram48_right.bind (run row30300Orientation.signs 32 0x743272a4743272a4743272a4b3a7a36543825362ba61321043653165a94253a872b6a365b265a25453613120b598b298a6857465826542652165619498648564a6549654)) = box30300_9_gram50_run0 := by decide +kernel

private def box30300_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram50_run0.bind (run row30300Orientation.signs 2 0x743272a4))).map Grid.toRows)
private def box30300_9_gram50_run32 : Option (Grid 12) := box30300_9_gram50_run32Rows.map Grid.ofRows
private theorem box30300_9_gram50_run32_eq : (box30300_9_gram50_run0.bind (run row30300Orientation.signs 2 0x743272a4)) = box30300_9_gram50_run32 := by decide +kernel

private theorem box30300_9_gram50_run : box30300_9_gram48_right.bind (run row30300Orientation.signs 34 0x743272a4743272a4743272a4b3a7a36543825362ba61321043653165a94253a872b6a365b265a25453613120b598b298a6857465826542652165619498648564a6549654) = box30300_9_gram50_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x743272a4743272a4743272a4b3a7a36543825362ba61321043653165a94253a872b6a365b265a25453613120b598b298a6857465826542652165619498648564a6549654 box30300_9_gram50_run0_eq (box30300_9_gram50_run32_eq)

private def box30300_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram50_run32 0 0 4 5 (97447563911085) false).map Grid.toRows)
private def box30300_9_gram50_left : Option (Grid 12) := box30300_9_gram50_leftRows.map Grid.ofRows
private theorem box30300_9_gram50_left_eq : splitChild? row30300Orientation.signs box30300_9_gram50_run32 0 0 4 5 (97447563911085) false = box30300_9_gram50_left := by decide +kernel

private def box30300_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram50_run32 0 0 4 5 (97447563911085) true).map Grid.toRows)
private def box30300_9_gram50_right : Option (Grid 12) := box30300_9_gram50_rightRows.map Grid.ofRows
private theorem box30300_9_gram50_right_eq : splitChild? row30300Orientation.signs box30300_9_gram50_run32 0 0 4 5 (97447563911085) true = box30300_9_gram50_right := by decide +kernel

private def box30300_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram50_left.bind (run row30300Orientation.signs 15 0x856353626352321053a831a6a195a985a685638521658564a95491546154))).map Grid.toRows)
private def box30300_9_gram51_run0 : Option (Grid 12) := box30300_9_gram51_run0Rows.map Grid.ofRows
private theorem box30300_9_gram51_run0_eq : (box30300_9_gram50_left.bind (run row30300Orientation.signs 15 0x856353626352321053a831a6a195a985a685638521658564a95491546154)) = box30300_9_gram51_run0 := by decide +kernel

private theorem box30300_9_gram51_run : box30300_9_gram50_left.bind (run row30300Orientation.signs 15 0x856353626352321053a831a6a195a985a685638521658564a95491546154) = box30300_9_gram51_run0 :=
  box30300_9_gram51_run0_eq

def box30300_9_gram51 : Tree 12 := .close 15 0x856353626352321053a831a6a195a985a685638521658564a95491546154
private theorem box30300_9_gram51_checked : box30300_9_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram51_run (by decide +kernel)

private def box30300_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram50_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b38553629732a36193613120321063a8b59893b772b6b29697b5a195a685b38581653165216575a472a4619498648564a954a6549654a25492549154))).map Grid.toRows)
private def box30300_9_gram52_run0 : Option (Grid 12) := box30300_9_gram52_run0Rows.map Grid.ofRows
private theorem box30300_9_gram52_run0_eq : (box30300_9_gram50_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b38553629732a36193613120321063a8b59893b772b6b29697b5a195a685b38581653165216575a472a4619498648564a954a6549654a25492549154)) = box30300_9_gram52_run0 := by decide +kernel

private def box30300_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram52_run0.bind (run row30300Orientation.signs 3 0x321032983198))).map Grid.toRows)
private def box30300_9_gram52_run32 : Option (Grid 12) := box30300_9_gram52_run32Rows.map Grid.ofRows
private theorem box30300_9_gram52_run32_eq : (box30300_9_gram52_run0.bind (run row30300Orientation.signs 3 0x321032983198)) = box30300_9_gram52_run32 := by decide +kernel

private theorem box30300_9_gram52_run : box30300_9_gram50_right.bind (run row30300Orientation.signs 35 0x32103298319893b7b3a7b38553629732a36193613120321063a8b59893b772b6b29697b5a195a685b38581653165216575a472a4619498648564a954a6549654a25492549154) = box30300_9_gram52_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x32103298319893b7b3a7b38553629732a36193613120321063a8b59893b772b6b29697b5a195a685b38581653165216575a472a4619498648564a954a6549654a25492549154 box30300_9_gram52_run0_eq (box30300_9_gram52_run32_eq)

def box30300_9_gram52 : Tree 12 := .close 35 0x32103298319893b7b3a7b38553629732a36193613120321063a8b59893b772b6b29697b5a195a685b38581653165216575a472a4619498648564a954a6549654a25492549154
private theorem box30300_9_gram52_checked : box30300_9_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram52_run (by decide +kernel)

def box30300_9_gram50 : Tree 12 := .split 34 0x743272a4743272a4743272a4b3a7a36543825362ba61321043653165a94253a872b6a365b265a25453613120b598b298a6857465826542652165619498648564a6549654 4 5 (97447563911085) box30300_9_gram51 box30300_9_gram52
private theorem box30300_9_gram50_checked : box30300_9_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram50_run box30300_9_gram50_left_eq box30300_9_gram50_right_eq box30300_9_gram51_checked box30300_9_gram52_checked

def box30300_9_gram48 : Tree 12 := .split 18 0x53a85398a361936193b8a6b1b361312021656194986496549651b1942194856491546154 5 6 (75180541847744) box30300_9_gram49 box30300_9_gram50
private theorem box30300_9_gram48_checked : box30300_9_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram48_run box30300_9_gram48_left_eq box30300_9_gram48_right_eq box30300_9_gram49_checked box30300_9_gram50_checked

private def box30300_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram47_right.bind (run row30300Orientation.signs 8 0xa6b1b1942194a954a654a25491546154))).map Grid.toRows)
private def box30300_9_gram53_run0 : Option (Grid 12) := box30300_9_gram53_run0Rows.map Grid.ofRows
private theorem box30300_9_gram53_run0_eq : (box30300_9_gram47_right.bind (run row30300Orientation.signs 8 0xa6b1b1942194a954a654a25491546154)) = box30300_9_gram53_run0 := by decide +kernel

private theorem box30300_9_gram53_run : box30300_9_gram47_right.bind (run row30300Orientation.signs 8 0xa6b1b1942194a954a654a25491546154) = box30300_9_gram53_run0 :=
  box30300_9_gram53_run0_eq

private def box30300_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram53_run0 0 0 5 6 (75180541847744) false).map Grid.toRows)
private def box30300_9_gram53_left : Option (Grid 12) := box30300_9_gram53_leftRows.map Grid.ofRows
private theorem box30300_9_gram53_left_eq : splitChild? row30300Orientation.signs box30300_9_gram53_run0 0 0 5 6 (75180541847744) false = box30300_9_gram53_left := by decide +kernel

private def box30300_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram53_run0 0 0 5 6 (75180541847744) true).map Grid.toRows)
private def box30300_9_gram53_right : Option (Grid 12) := box30300_9_gram53_rightRows.map Grid.ofRows
private theorem box30300_9_gram53_right_eq : splitChild? row30300Orientation.signs box30300_9_gram53_run0 0 0 5 6 (75180541847744) true = box30300_9_gram53_right := by decide +kernel

private def box30300_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram53_left.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba4365a265316572a4b1949254536153a8539872b6b465b26542658164ba61a36193614251312093b8b598b29874658265b1658165216561949864856496549651))).map Grid.toRows)
private def box30300_9_gram54_run0 : Option (Grid 12) := box30300_9_gram54_run0Rows.map Grid.ofRows
private theorem box30300_9_gram54_run0_eq : (box30300_9_gram53_left.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba4365a265316572a4b1949254536153a8539872b6b465b26542658164ba61a36193614251312093b8b598b29874658265b1658165216561949864856496549651)) = box30300_9_gram54_run0 := by decide +kernel

private def box30300_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram54_run0.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba))).map Grid.toRows)
private def box30300_9_gram54_run32 : Option (Grid 12) := box30300_9_gram54_run32Rows.map Grid.ofRows
private theorem box30300_9_gram54_run32_eq : (box30300_9_gram54_run0.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba)) = box30300_9_gram54_run32 := by decide +kernel

private def box30300_9_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram54_run32.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7))).map Grid.toRows)
private def box30300_9_gram54_run64 : Option (Grid 12) := box30300_9_gram54_run64Rows.map Grid.ofRows
private theorem box30300_9_gram54_run64_eq : (box30300_9_gram54_run32.bind (run row30300Orientation.signs 32 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7)) = box30300_9_gram54_run64 := by decide +kernel

private def box30300_9_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram54_run64.bind (run row30300Orientation.signs 3 0x826585648593))).map Grid.toRows)
private def box30300_9_gram54_run96 : Option (Grid 12) := box30300_9_gram54_run96Rows.map Grid.ofRows
private theorem box30300_9_gram54_run96_eq : (box30300_9_gram54_run64.bind (run row30300Orientation.signs 3 0x826585648593)) = box30300_9_gram54_run96 := by decide +kernel

private theorem box30300_9_gram54_run : box30300_9_gram53_left.bind (run row30300Orientation.signs 99 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba4365a265316572a4b1949254536153a8539872b6b465b26542658164ba61a36193614251312093b8b598b29874658265b1658165216561949864856496549651) = box30300_9_gram54_run96 :=
  run_from_eq row30300Orientation.signs 32 67 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba4365a265316572a4b1949254536153a8539872b6b465b26542658164ba61a36193614251312093b8b598b29874658265b1658165216561949864856496549651 box30300_9_gram54_run0_eq (run_from_eq row30300Orientation.signs 32 35 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba box30300_9_gram54_run32_eq (run_from_eq row30300Orientation.signs 32 3 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7 box30300_9_gram54_run64_eq (box30300_9_gram54_run96_eq)))

def box30300_9_gram54 : Tree 12 := .close 99 0x826585648593829365839253938253626352321063985398319893b7b376b38576b1539893b77196b376718376b187b976b9719575837183973287b993b772a4973274b993b7973293b7b3a797b575a472a47432a36175ba74b997b5a19575a472a4a9427432a6b174b997b5a195b385a26572a44382a9427432a6b1ba6193615361321075ba4365a265316572a4b1949254536153a8539872b6b465b26542658164ba61a36193614251312093b8b598b29874658265b1658165216561949864856496549651
private theorem box30300_9_gram54_checked : box30300_9_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram54_run (by decide +kernel)

private def box30300_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram53_right.bind (run row30300Orientation.signs 13 0x93b842b6b265a265b594b3613120b286b4658265b16521658564))).map Grid.toRows)
private def box30300_9_gram55_run0 : Option (Grid 12) := box30300_9_gram55_run0Rows.map Grid.ofRows
private theorem box30300_9_gram55_run0_eq : (box30300_9_gram53_right.bind (run row30300Orientation.signs 13 0x93b842b6b265a265b594b3613120b286b4658265b16521658564)) = box30300_9_gram55_run0 := by decide +kernel

private theorem box30300_9_gram55_run : box30300_9_gram53_right.bind (run row30300Orientation.signs 13 0x93b842b6b265a265b594b3613120b286b4658265b16521658564) = box30300_9_gram55_run0 :=
  box30300_9_gram55_run0_eq

private def box30300_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram55_run0 0 0 4 5 (108852203457111) false).map Grid.toRows)
private def box30300_9_gram55_left : Option (Grid 12) := box30300_9_gram55_leftRows.map Grid.ofRows
private theorem box30300_9_gram55_left_eq : splitChild? row30300Orientation.signs box30300_9_gram55_run0 0 0 4 5 (108852203457111) false = box30300_9_gram55_left := by decide +kernel

private def box30300_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram55_run0 0 0 4 5 (108852203457111) true).map Grid.toRows)
private def box30300_9_gram55_right : Option (Grid 12) := box30300_9_gram55_rightRows.map Grid.ofRows
private theorem box30300_9_gram55_right_eq : splitChild? row30300Orientation.signs box30300_9_gram55_run0 0 0 4 5 (108852203457111) true = box30300_9_gram55_right := by decide +kernel

private def box30300_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram55_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195b385316572a4a6b1a3615361a94174b953a8539897b5a1957465b1942194a95492548154a942a36193613120b598826542658165216561949864856496549154))).map Grid.toRows)
private def box30300_9_gram56_run0 : Option (Grid 12) := box30300_9_gram56_run0Rows.map Grid.ofRows
private theorem box30300_9_gram56_run0_eq : (box30300_9_gram55_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195b385316572a4a6b1a3615361a94174b953a8539897b5a1957465b1942194a95492548154a942a36193613120b598826542658165216561949864856496549154)) = box30300_9_gram56_run0 := by decide +kernel

private def box30300_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram56_run0.bind (run row30300Orientation.signs 15 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195))).map Grid.toRows)
private def box30300_9_gram56_run32 : Option (Grid 12) := box30300_9_gram56_run32Rows.map Grid.ofRows
private theorem box30300_9_gram56_run32_eq : (box30300_9_gram56_run0.bind (run row30300Orientation.signs 15 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195)) = box30300_9_gram56_run32 := by decide +kernel

private theorem box30300_9_gram56_run : box30300_9_gram55_left.bind (run row30300Orientation.signs 47 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195b385316572a4a6b1a3615361a94174b953a8539897b5a1957465b1942194a95492548154a942a36193613120b598826542658165216561949864856496549154) = box30300_9_gram56_run32 :=
  run_from_eq row30300Orientation.signs 32 15 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195b385316572a4a6b1a3615361a94174b953a8539897b5a1957465b1942194a95492548154a942a36193613120b598826542658165216561949864856496549154 box30300_9_gram56_run0_eq (box30300_9_gram56_run32_eq)

def box30300_9_gram56 : Tree 12 := .close 47 0x32103298319893b7b3a7b38553629732ba61a3619361321093b7b3a7a195b385316572a4a6b1a3615361a94174b953a8539897b5a1957465b1942194a95492548154a942a36193613120b598826542658165216561949864856496549154
private theorem box30300_9_gram56_checked : box30300_9_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram56_run (by decide +kernel)

private def box30300_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram55_right.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251405150213120b5985398a1957465a265216575a4b194618498548154a942a6b193619251b4657465826581652165b19421948564a954a6549654a25491546154))).map Grid.toRows)
private def box30300_9_gram57_run0 : Option (Grid 12) := box30300_9_gram57_run0Rows.map Grid.ofRows
private theorem box30300_9_gram57_run0_eq : (box30300_9_gram55_right.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251405150213120b5985398a1957465a265216575a4b194618498548154a942a6b193619251b4657465826581652165b19421948564a954a6549654a25491546154)) = box30300_9_gram57_run0 := by decide +kernel

private def box30300_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram57_run0.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251))).map Grid.toRows)
private def box30300_9_gram57_run32 : Option (Grid 12) := box30300_9_gram57_run32Rows.map Grid.ofRows
private theorem box30300_9_gram57_run32_eq : (box30300_9_gram57_run0.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251)) = box30300_9_gram57_run32 := by decide +kernel

private def box30300_9_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram57_run32.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a3619361))).map Grid.toRows)
private def box30300_9_gram57_run64 : Option (Grid 12) := box30300_9_gram57_run64Rows.map Grid.ofRows
private theorem box30300_9_gram57_run64_eq : (box30300_9_gram57_run32.bind (run row30300Orientation.signs 32 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a3619361)) = box30300_9_gram57_run64 := by decide +kernel

private def box30300_9_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram57_run64.bind (run row30300Orientation.signs 11 0x219592737263938276b171303210319893b771967096))).map Grid.toRows)
private def box30300_9_gram57_run96 : Option (Grid 12) := box30300_9_gram57_run96Rows.map Grid.ofRows
private theorem box30300_9_gram57_run96_eq : (box30300_9_gram57_run64.bind (run row30300Orientation.signs 11 0x219592737263938276b171303210319893b771967096)) = box30300_9_gram57_run96 := by decide +kernel

private theorem box30300_9_gram57_run : box30300_9_gram55_right.bind (run row30300Orientation.signs 107 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251405150213120b5985398a1957465a265216575a4b194618498548154a942a6b193619251b4657465826581652165b19421948564a954a6549654a25491546154) = box30300_9_gram57_run96 :=
  run_from_eq row30300Orientation.signs 32 75 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251405150213120b5985398a1957465a265216575a4b194618498548154a942a6b193619251b4657465826581652165b19421948564a954a6549654a25491546154 box30300_9_gram57_run0_eq (run_from_eq row30300Orientation.signs 32 43 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251 box30300_9_gram57_run32_eq (run_from_eq row30300Orientation.signs 32 11 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a3619361 box30300_9_gram57_run64_eq (box30300_9_gram57_run96_eq)))

def box30300_9_gram57 : Tree 12 := .close 107 0x219592737263938276b171303210319893b771967096b3767195b385973276a193615361925190515021329063a8539893b7b3a772b697b571a5a195b385b265316575a472a421946052534290425042a6b1a361936153619251425190514051a9415021312075ba74b963a8b59897b5a19574653165216575a4619421949864a9549654a94253425042a6b1ba61a361965192514251405150213120b5985398a1957465a265216575a4b194618498548154a942a6b193619251b4657465826581652165b19421948564a954a6549654a25491546154
private theorem box30300_9_gram57_checked : box30300_9_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram57_run (by decide +kernel)

def box30300_9_gram55 : Tree 12 := .split 13 0x93b842b6b265a265b594b3613120b286b4658265b16521658564 4 5 (108852203457111) box30300_9_gram56 box30300_9_gram57
private theorem box30300_9_gram55_checked : box30300_9_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram55_run box30300_9_gram55_left_eq box30300_9_gram55_right_eq box30300_9_gram56_checked box30300_9_gram57_checked

def box30300_9_gram53 : Tree 12 := .split 8 0xa6b1b1942194a954a654a25491546154 5 6 (75180541847744) box30300_9_gram54 box30300_9_gram55
private theorem box30300_9_gram53_checked : box30300_9_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram53_run box30300_9_gram53_left_eq box30300_9_gram53_right_eq box30300_9_gram54_checked box30300_9_gram55_checked

def box30300_9_gram47 : Tree 12 := .split 0 0x0 4 5 (103149883684098) box30300_9_gram48 box30300_9_gram53
theorem box30300_9_gram47_checked : box30300_9_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram47_run box30300_9_gram47_left_eq box30300_9_gram47_right_eq box30300_9_gram48_checked box30300_9_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
