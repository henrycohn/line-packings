module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

/-! # Gram checks for row 17501 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17501_13_gram10_run : box17501_13_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_13_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_13_gram2_right

private def box17501_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram2_right 0 0 2 3 (52890138313962) false).map Grid.toRows)
private def box17501_13_gram10_left : Option (Grid 12) := box17501_13_gram10_leftRows.map Grid.ofRows
private theorem box17501_13_gram10_left_eq : splitChild? row17501Orientation.signs box17501_13_gram2_right 0 0 2 3 (52890138313962) false = box17501_13_gram10_left := by decide +kernel

private def box17501_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram2_right 0 0 2 3 (52890138313962) true).map Grid.toRows)
private def box17501_13_gram10_right : Option (Grid 12) := box17501_13_gram10_rightRows.map Grid.ofRows
private theorem box17501_13_gram10_right_eq : splitChild? row17501Orientation.signs box17501_13_gram2_right 0 0 2 3 (52890138313962) true = box17501_13_gram10_right := by decide +kernel

private def box17501_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram10_left.bind (run row17501Orientation.signs 3 0x613280322130))).map Grid.toRows)
private def box17501_13_gram11_run0 : Option (Grid 12) := box17501_13_gram11_run0Rows.map Grid.ofRows
private theorem box17501_13_gram11_run0_eq : (box17501_13_gram10_left.bind (run row17501Orientation.signs 3 0x613280322130)) = box17501_13_gram11_run0 := by decide +kernel

private theorem box17501_13_gram11_run : box17501_13_gram10_left.bind (run row17501Orientation.signs 3 0x613280322130) = box17501_13_gram11_run0 :=
  box17501_13_gram11_run0_eq

private def box17501_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram11_run0 0 0 3 6 (-140980850685607) false).map Grid.toRows)
private def box17501_13_gram11_left : Option (Grid 12) := box17501_13_gram11_leftRows.map Grid.ofRows
private theorem box17501_13_gram11_left_eq : splitChild? row17501Orientation.signs box17501_13_gram11_run0 0 0 3 6 (-140980850685607) false = box17501_13_gram11_left := by decide +kernel

private def box17501_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram11_run0 0 0 3 6 (-140980850685607) true).map Grid.toRows)
private def box17501_13_gram11_right : Option (Grid 12) := box17501_13_gram11_rightRows.map Grid.ofRows
private theorem box17501_13_gram11_right_eq : splitChild? row17501Orientation.signs box17501_13_gram11_run0 0 0 3 6 (-140980850685607) true = box17501_13_gram11_right := by decide +kernel

private def box17501_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram11_left.bind (run row17501Orientation.signs 6 0x619385929180928692839863))).map Grid.toRows)
private def box17501_13_gram12_run0 : Option (Grid 12) := box17501_13_gram12_run0Rows.map Grid.ofRows
private theorem box17501_13_gram12_run0_eq : (box17501_13_gram11_left.bind (run row17501Orientation.signs 6 0x619385929180928692839863)) = box17501_13_gram12_run0 := by decide +kernel

private theorem box17501_13_gram12_run : box17501_13_gram11_left.bind (run row17501Orientation.signs 6 0x619385929180928692839863) = box17501_13_gram12_run0 :=
  box17501_13_gram12_run0_eq

private def box17501_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram12_run0 0 0 2 3 (40286215208145) false).map Grid.toRows)
private def box17501_13_gram12_left : Option (Grid 12) := box17501_13_gram12_leftRows.map Grid.ofRows
private theorem box17501_13_gram12_left_eq : splitChild? row17501Orientation.signs box17501_13_gram12_run0 0 0 2 3 (40286215208145) false = box17501_13_gram12_left := by decide +kernel

private def box17501_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram12_run0 0 0 2 3 (40286215208145) true).map Grid.toRows)
private def box17501_13_gram12_right : Option (Grid 12) := box17501_13_gram12_rightRows.map Grid.ofRows
private theorem box17501_13_gram12_right_eq : splitChild? row17501Orientation.signs box17501_13_gram12_run0 0 0 2 3 (40286215208145) true = box17501_13_gram12_right := by decide +kernel

private def box17501_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram12_left.bind (run row17501Orientation.signs 10 0x53868532b6819180538653628132613280322130))).map Grid.toRows)
private def box17501_13_gram13_run0 : Option (Grid 12) := box17501_13_gram13_run0Rows.map Grid.ofRows
private theorem box17501_13_gram13_run0_eq : (box17501_13_gram12_left.bind (run row17501Orientation.signs 10 0x53868532b6819180538653628132613280322130)) = box17501_13_gram13_run0 := by decide +kernel

private theorem box17501_13_gram13_run : box17501_13_gram12_left.bind (run row17501Orientation.signs 10 0x53868532b6819180538653628132613280322130) = box17501_13_gram13_run0 :=
  box17501_13_gram13_run0_eq

private def box17501_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram13_run0 0 0 3 6 (-152310706543935) false).map Grid.toRows)
private def box17501_13_gram13_left : Option (Grid 12) := box17501_13_gram13_leftRows.map Grid.ofRows
private theorem box17501_13_gram13_left_eq : splitChild? row17501Orientation.signs box17501_13_gram13_run0 0 0 3 6 (-152310706543935) false = box17501_13_gram13_left := by decide +kernel

private def box17501_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram13_run0 0 0 3 6 (-152310706543935) true).map Grid.toRows)
private def box17501_13_gram13_right : Option (Grid 12) := box17501_13_gram13_rightRows.map Grid.ofRows
private theorem box17501_13_gram13_right_eq : splitChild? row17501Orientation.signs box17501_13_gram13_run0 0 0 3 6 (-152310706543935) true = box17501_13_gram13_right := by decide +kernel

private def box17501_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram13_left.bind (run row17501Orientation.signs 19 0x71208296a395739592834253432195865386425385328296b986538661939283986353624321))).map Grid.toRows)
private def box17501_13_gram14_run0 : Option (Grid 12) := box17501_13_gram14_run0Rows.map Grid.ofRows
private theorem box17501_13_gram14_run0_eq : (box17501_13_gram13_left.bind (run row17501Orientation.signs 19 0x71208296a395739592834253432195865386425385328296b986538661939283986353624321)) = box17501_13_gram14_run0 := by decide +kernel

private theorem box17501_13_gram14_run : box17501_13_gram13_left.bind (run row17501Orientation.signs 19 0x71208296a395739592834253432195865386425385328296b986538661939283986353624321) = box17501_13_gram14_run0 :=
  box17501_13_gram14_run0_eq

private def box17501_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram14_run0 0 0 2 3 (33984253655236) false).map Grid.toRows)
private def box17501_13_gram14_left : Option (Grid 12) := box17501_13_gram14_leftRows.map Grid.ofRows
private theorem box17501_13_gram14_left_eq : splitChild? row17501Orientation.signs box17501_13_gram14_run0 0 0 2 3 (33984253655236) false = box17501_13_gram14_left := by decide +kernel

private def box17501_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram14_run0 0 0 2 3 (33984253655236) true).map Grid.toRows)
private def box17501_13_gram14_right : Option (Grid 12) := box17501_13_gram14_rightRows.map Grid.ofRows
private theorem box17501_13_gram14_right_eq : splitChild? row17501Orientation.signs box17501_13_gram14_run0 0 0 2 3 (33984253655236) true = box17501_13_gram14_right := by decide +kernel

private def box17501_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram14_left.bind (run row17501Orientation.signs 20 0x73957532a243ba4297a5a3957395a243958697a5a395853295864253536285326132432121307320))).map Grid.toRows)
private def box17501_13_gram15_run0 : Option (Grid 12) := box17501_13_gram15_run0Rows.map Grid.ofRows
private theorem box17501_13_gram15_run0_eq : (box17501_13_gram14_left.bind (run row17501Orientation.signs 20 0x73957532a243ba4297a5a3957395a243958697a5a395853295864253536285326132432121307320)) = box17501_13_gram15_run0 := by decide +kernel

private theorem box17501_13_gram15_run : box17501_13_gram14_left.bind (run row17501Orientation.signs 20 0x73957532a243ba4297a5a3957395a243958697a5a395853295864253536285326132432121307320) = box17501_13_gram15_run0 :=
  box17501_13_gram15_run0_eq

private def box17501_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram15_run0 0 0 3 6 (-157975634473099) false).map Grid.toRows)
private def box17501_13_gram15_left : Option (Grid 12) := box17501_13_gram15_leftRows.map Grid.ofRows
private theorem box17501_13_gram15_left_eq : splitChild? row17501Orientation.signs box17501_13_gram15_run0 0 0 3 6 (-157975634473099) false = box17501_13_gram15_left := by decide +kernel

private def box17501_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram15_run0 0 0 3 6 (-157975634473099) true).map Grid.toRows)
private def box17501_13_gram15_right : Option (Grid 12) := box17501_13_gram15_rightRows.map Grid.ofRows
private theorem box17501_13_gram15_right_eq : splitChild? row17501Orientation.signs box17501_13_gram15_run0 0 0 3 6 (-157975634473099) true = box17501_13_gram15_right := by decide +kernel

private def box17501_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram15_left.bind (run row17501Orientation.signs 32 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a49083a2534253a543a243a072ba4285328432803270325032b681b2814321958653869286a3958193619392839863856382639163a2534253a543536261326032))).map Grid.toRows)
private def box17501_13_gram16_run0 : Option (Grid 12) := box17501_13_gram16_run0Rows.map Grid.ofRows
private theorem box17501_13_gram16_run0_eq : (box17501_13_gram15_left.bind (run row17501Orientation.signs 32 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a49083a2534253a543a243a072ba4285328432803270325032b681b2814321958653869286a3958193619392839863856382639163a2534253a543536261326032)) = box17501_13_gram16_run0 := by decide +kernel

private def box17501_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram16_run0.bind (run row17501Orientation.signs 25 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a4))).map Grid.toRows)
private def box17501_13_gram16_run32 : Option (Grid 12) := box17501_13_gram16_run32Rows.map Grid.ofRows
private theorem box17501_13_gram16_run32_eq : (box17501_13_gram16_run0.bind (run row17501Orientation.signs 25 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a4)) = box17501_13_gram16_run32 := by decide +kernel

private theorem box17501_13_gram16_run : box17501_13_gram15_left.bind (run row17501Orientation.signs 57 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a49083a2534253a543a243a072ba4285328432803270325032b681b2814321958653869286a3958193619392839863856382639163a2534253a543536261326032) = box17501_13_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 25 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a49083a2534253a543a243a072ba4285328432803270325032b681b2814321958653869286a3958193619392839863856382639163a2534253a543536261326032 box17501_13_gram16_run0_eq (box17501_13_gram16_run32_eq)

def box17501_13_gram16 : Tree 12 := .close 57 0x92ba92a8a2b7a895a8b4b983b283ba6384b2b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a79586a395a095b3a49083a2534253a543a243a072ba4285328432803270325032b681b2814321958653869286a3958193619392839863856382639163a2534253a543536261326032
private theorem box17501_13_gram16_checked : box17501_13_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram16_run (by decide +kernel)

private def box17501_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram15_right.bind (run row17501Orientation.signs 32 0x32b773a5a395b3a4a543b243b382ba72b342ba32b2a79586a395a543a243ba92b382b97285327532b981b281b2a78296958697a573a5a39585938193986392639163a25392534253a54353627532))).map Grid.toRows)
private def box17501_13_gram17_run0 : Option (Grid 12) := box17501_13_gram17_run0Rows.map Grid.ofRows
private theorem box17501_13_gram17_run0_eq : (box17501_13_gram15_right.bind (run row17501Orientation.signs 32 0x32b773a5a395b3a4a543b243b382ba72b342ba32b2a79586a395a543a243ba92b382b97285327532b981b281b2a78296958697a573a5a39585938193986392639163a25392534253a54353627532)) = box17501_13_gram17_run0 := by decide +kernel

private def box17501_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram17_run0.bind (run row17501Orientation.signs 7 0x32b773a5a395b3a4a543b243b382))).map Grid.toRows)
private def box17501_13_gram17_run32 : Option (Grid 12) := box17501_13_gram17_run32Rows.map Grid.ofRows
private theorem box17501_13_gram17_run32_eq : (box17501_13_gram17_run0.bind (run row17501Orientation.signs 7 0x32b773a5a395b3a4a543b243b382)) = box17501_13_gram17_run32 := by decide +kernel

private theorem box17501_13_gram17_run : box17501_13_gram15_right.bind (run row17501Orientation.signs 39 0x32b773a5a395b3a4a543b243b382ba72b342ba32b2a79586a395a543a243ba92b382b97285327532b981b281b2a78296958697a573a5a39585938193986392639163a25392534253a54353627532) = box17501_13_gram17_run32 :=
  run_from_eq row17501Orientation.signs 32 7 0x32b773a5a395b3a4a543b243b382ba72b342ba32b2a79586a395a543a243ba92b382b97285327532b981b281b2a78296958697a573a5a39585938193986392639163a25392534253a54353627532 box17501_13_gram17_run0_eq (box17501_13_gram17_run32_eq)

def box17501_13_gram17 : Tree 12 := .close 39 0x32b773a5a395b3a4a543b243b382ba72b342ba32b2a79586a395a543a243ba92b382b97285327532b981b281b2a78296958697a573a5a39585938193986392639163a25392534253a54353627532
private theorem box17501_13_gram17_checked : box17501_13_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram17_run (by decide +kernel)

def box17501_13_gram15 : Tree 12 := .split 20 0x73957532a243ba4297a5a3957395a243958697a5a395853295864253536285326132432121307320 3 6 (-157975634473099) box17501_13_gram16 box17501_13_gram17
private theorem box17501_13_gram15_checked : box17501_13_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram15_run box17501_13_gram15_left_eq box17501_13_gram15_right_eq box17501_13_gram16_checked box17501_13_gram17_checked

private def box17501_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram14_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b9729762956287b176b1b981b681b281826192318721532143217120b287829697a5a3958193926391634253a5439562536251627132613270329231872143212130))).map Grid.toRows)
private def box17501_13_gram18_run0 : Option (Grid 12) := box17501_13_gram18_run0Rows.map Grid.ofRows
private theorem box17501_13_gram18_run0_eq : (box17501_13_gram14_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b9729762956287b176b1b981b681b281826192318721532143217120b287829697a5a3958193926391634253a5439562536251627132613270329231872143212130)) = box17501_13_gram18_run0 := by decide +kernel

private def box17501_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram18_run0.bind (run row17501Orientation.signs 7 0xb297b29697a5a54375929782b972))).map Grid.toRows)
private def box17501_13_gram18_run32 : Option (Grid 12) := box17501_13_gram18_run32Rows.map Grid.ofRows
private theorem box17501_13_gram18_run32_eq : (box17501_13_gram18_run0.bind (run row17501Orientation.signs 7 0xb297b29697a5a54375929782b972)) = box17501_13_gram18_run32 := by decide +kernel

private theorem box17501_13_gram18_run : box17501_13_gram14_right.bind (run row17501Orientation.signs 39 0xb297b29697a5a54375929782b9729762956287b176b1b981b681b281826192318721532143217120b287829697a5a3958193926391634253a5439562536251627132613270329231872143212130) = box17501_13_gram18_run32 :=
  run_from_eq row17501Orientation.signs 32 7 0xb297b29697a5a54375929782b9729762956287b176b1b981b681b281826192318721532143217120b287829697a5a3958193926391634253a5439562536251627132613270329231872143212130 box17501_13_gram18_run0_eq (box17501_13_gram18_run32_eq)

def box17501_13_gram18 : Tree 12 := .close 39 0xb297b29697a5a54375929782b9729762956287b176b1b981b681b281826192318721532143217120b287829697a5a3958193926391634253a5439562536251627132613270329231872143212130
private theorem box17501_13_gram18_checked : box17501_13_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram18_run (by decide +kernel)

def box17501_13_gram14 : Tree 12 := .split 19 0x71208296a395739592834253432195865386425385328296b986538661939283986353624321 2 3 (33984253655236) box17501_13_gram15 box17501_13_gram18
private theorem box17501_13_gram14_checked : box17501_13_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram14_run box17501_13_gram14_left_eq box17501_13_gram14_right_eq box17501_13_gram15_checked box17501_13_gram18_checked

private def box17501_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram13_right.bind (run row17501Orientation.signs 17 0x9586a3957395b3828532829695869263425385324321928398639163425353624321))).map Grid.toRows)
private def box17501_13_gram19_run0 : Option (Grid 12) := box17501_13_gram19_run0Rows.map Grid.ofRows
private theorem box17501_13_gram19_run0_eq : (box17501_13_gram13_right.bind (run row17501Orientation.signs 17 0x9586a3957395b3828532829695869263425385324321928398639163425353624321)) = box17501_13_gram19_run0 := by decide +kernel

private theorem box17501_13_gram19_run : box17501_13_gram13_right.bind (run row17501Orientation.signs 17 0x9586a3957395b3828532829695869263425385324321928398639163425353624321) = box17501_13_gram19_run0 :=
  box17501_13_gram19_run0_eq

private def box17501_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram19_run0 0 0 2 3 (33984253655236) false).map Grid.toRows)
private def box17501_13_gram19_left : Option (Grid 12) := box17501_13_gram19_leftRows.map Grid.ofRows
private theorem box17501_13_gram19_left_eq : splitChild? row17501Orientation.signs box17501_13_gram19_run0 0 0 2 3 (33984253655236) false = box17501_13_gram19_left := by decide +kernel

private def box17501_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram19_run0 0 0 2 3 (33984253655236) true).map Grid.toRows)
private def box17501_13_gram19_right : Option (Grid 12) := box17501_13_gram19_rightRows.map Grid.ofRows
private theorem box17501_13_gram19_right_eq : splitChild? row17501Orientation.signs box17501_13_gram19_run0 0 0 2 3 (33984253655236) true = box17501_13_gram19_right := by decide +kernel

private def box17501_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram19_left.bind (run row17501Orientation.signs 32 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b5849753a24373829562ba42853275328432813287b1b281872171208296a39585939263a25342535362813271327032432121307320))).map Grid.toRows)
private def box17501_13_gram20_run0 : Option (Grid 12) := box17501_13_gram20_run0Rows.map Grid.ofRows
private theorem box17501_13_gram20_run0_eq : (box17501_13_gram19_left.bind (run row17501Orientation.signs 32 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b5849753a24373829562ba42853275328432813287b1b281872171208296a39585939263a25342535362813271327032432121307320)) = box17501_13_gram20_run0 := by decide +kernel

private def box17501_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram20_run0.bind (run row17501Orientation.signs 16 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281))).map Grid.toRows)
private def box17501_13_gram20_run32 : Option (Grid 12) := box17501_13_gram20_run32Rows.map Grid.ofRows
private theorem box17501_13_gram20_run32_eq : (box17501_13_gram20_run0.bind (run row17501Orientation.signs 16 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281)) = box17501_13_gram20_run32 := by decide +kernel

private theorem box17501_13_gram20_run : box17501_13_gram19_left.bind (run row17501Orientation.signs 48 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b5849753a24373829562ba42853275328432813287b1b281872171208296a39585939263a25342535362813271327032432121307320) = box17501_13_gram20_run32 :=
  run_from_eq row17501Orientation.signs 32 16 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b5849753a24373829562ba42853275328432813287b1b281872171208296a39585939263a25342535362813271327032432121307320 box17501_13_gram20_run0_eq (box17501_13_gram20_run32_eq)

def box17501_13_gram20 : Tree 12 := .close 48 0x214343b2b382b2a7ba95b983b573a543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b5849753a24373829562ba42853275328432813287b1b281872171208296a39585939263a25342535362813271327032432121307320
private theorem box17501_13_gram20_checked : box17501_13_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram20_run (by decide +kernel)

private def box17501_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram19_right.bind (run row17501Orientation.signs 31 0x42b8b2a7ba95b584a543a243ba72b97295628432b981b281a241829697a5a39585938193b983928391634253a243a1439562536261329231b32143212130))).map Grid.toRows)
private def box17501_13_gram21_run0 : Option (Grid 12) := box17501_13_gram21_run0Rows.map Grid.ofRows
private theorem box17501_13_gram21_run0_eq : (box17501_13_gram19_right.bind (run row17501Orientation.signs 31 0x42b8b2a7ba95b584a543a243ba72b97295628432b981b281a241829697a5a39585938193b983928391634253a243a1439562536261329231b32143212130)) = box17501_13_gram21_run0 := by decide +kernel

private theorem box17501_13_gram21_run : box17501_13_gram19_right.bind (run row17501Orientation.signs 31 0x42b8b2a7ba95b584a543a243ba72b97295628432b981b281a241829697a5a39585938193b983928391634253a243a1439562536261329231b32143212130) = box17501_13_gram21_run0 :=
  box17501_13_gram21_run0_eq

def box17501_13_gram21 : Tree 12 := .close 31 0x42b8b2a7ba95b584a543a243ba72b97295628432b981b281a241829697a5a39585938193b983928391634253a243a1439562536261329231b32143212130
private theorem box17501_13_gram21_checked : box17501_13_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram21_run (by decide +kernel)

def box17501_13_gram19 : Tree 12 := .split 17 0x9586a3957395b3828532829695869263425385324321928398639163425353624321 2 3 (33984253655236) box17501_13_gram20 box17501_13_gram21
private theorem box17501_13_gram19_checked : box17501_13_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box17501_13_gram19_run box17501_13_gram19_left_eq box17501_13_gram19_right_eq box17501_13_gram20_checked box17501_13_gram21_checked

def box17501_13_gram13 : Tree 12 := .split 10 0x53868532b6819180538653628132613280322130 3 6 (-152310706543935) box17501_13_gram14 box17501_13_gram19
private theorem box17501_13_gram13_checked : box17501_13_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram13_run box17501_13_gram13_left_eq box17501_13_gram13_right_eq box17501_13_gram14_checked box17501_13_gram19_checked

private def box17501_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram12_right.bind (run row17501Orientation.signs 32 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a3958193a543a24395624031532143214230a395b9839283956251629832a34192314031b32143214210b28782965386619392839163536261324031432140212130))).map Grid.toRows)
private def box17501_13_gram22_run0 : Option (Grid 12) := box17501_13_gram22_run0Rows.map Grid.ofRows
private theorem box17501_13_gram22_run0_eq : (box17501_13_gram12_right.bind (run row17501Orientation.signs 32 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a3958193a543a24395624031532143214230a395b9839283956251629832a34192314031b32143214210b28782965386619392839163536261324031432140212130)) = box17501_13_gram22_run0 := by decide +kernel

private def box17501_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram22_run0.bind (run row17501Orientation.signs 32 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a395))).map Grid.toRows)
private def box17501_13_gram22_run32 : Option (Grid 12) := box17501_13_gram22_run32Rows.map Grid.ofRows
private theorem box17501_13_gram22_run32_eq : (box17501_13_gram22_run0.bind (run row17501Orientation.signs 32 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a395)) = box17501_13_gram22_run32 := by decide +kernel

private def box17501_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram22_run32.bind (run row17501Orientation.signs 3 0xba84a893ba43))).map Grid.toRows)
private def box17501_13_gram22_run64 : Option (Grid 12) := box17501_13_gram22_run64Rows.map Grid.ofRows
private theorem box17501_13_gram22_run64_eq : (box17501_13_gram22_run32.bind (run row17501Orientation.signs 3 0xba84a893ba43)) = box17501_13_gram22_run64 := by decide +kernel

private theorem box17501_13_gram22_run : box17501_13_gram12_right.bind (run row17501Orientation.signs 67 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a3958193a543a24395624031532143214230a395b9839283956251629832a34192314031b32143214210b28782965386619392839163536261324031432140212130) = box17501_13_gram22_run64 :=
  run_from_eq row17501Orientation.signs 32 35 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a3958193a543a24395624031532143214230a395b9839283956251629832a34192314031b32143214210b28782965386619392839163536261324031432140212130 box17501_13_gram22_run0_eq (run_from_eq row17501Orientation.signs 32 3 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a395 box17501_13_gram22_run32_eq (box17501_13_gram22_run64_eq))

def box17501_13_gram22 : Tree 12 := .close 67 0xba84a893ba4398b284b2a3b2b9a2ba92b982b382ba72b972b2818261b3214230a2b7b2a7a3958193619398639163a543a243ba4263428432b28182614031642143214230a3958193a543a24395624031532143214230a395b9839283956251629832a34192314031b32143214210b28782965386619392839163536261324031432140212130
private theorem box17501_13_gram22_checked : box17501_13_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram22_run (by decide +kernel)

def box17501_13_gram12 : Tree 12 := .split 6 0x619385929180928692839863 2 3 (40286215208145) box17501_13_gram13 box17501_13_gram22
private theorem box17501_13_gram12_checked : box17501_13_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram12_run box17501_13_gram12_left_eq box17501_13_gram12_right_eq box17501_13_gram13_checked box17501_13_gram22_checked

private def box17501_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram11_right.bind (run row17501Orientation.signs 6 0x516261939180859692839863))).map Grid.toRows)
private def box17501_13_gram23_run0 : Option (Grid 12) := box17501_13_gram23_run0Rows.map Grid.ofRows
private theorem box17501_13_gram23_run0_eq : (box17501_13_gram11_right.bind (run row17501Orientation.signs 6 0x516261939180859692839863)) = box17501_13_gram23_run0 := by decide +kernel

private theorem box17501_13_gram23_run : box17501_13_gram11_right.bind (run row17501Orientation.signs 6 0x516261939180859692839863) = box17501_13_gram23_run0 :=
  box17501_13_gram23_run0_eq

private def box17501_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram23_run0 0 0 2 3 (40286215208145) false).map Grid.toRows)
private def box17501_13_gram23_left : Option (Grid 12) := box17501_13_gram23_leftRows.map Grid.ofRows
private theorem box17501_13_gram23_left_eq : splitChild? row17501Orientation.signs box17501_13_gram23_run0 0 0 2 3 (40286215208145) false = box17501_13_gram23_left := by decide +kernel

private def box17501_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram23_run0 0 0 2 3 (40286215208145) true).map Grid.toRows)
private def box17501_13_gram23_right : Option (Grid 12) := box17501_13_gram23_rightRows.map Grid.ofRows
private theorem box17501_13_gram23_right_eq : splitChild? row17501Orientation.signs box17501_13_gram23_run0 0 0 2 3 (40286215208145) true = box17501_13_gram23_right := by decide +kernel

private def box17501_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram23_left.bind (run row17501Orientation.signs 7 0x5386856281328296926392832130))).map Grid.toRows)
private def box17501_13_gram24_run0 : Option (Grid 12) := box17501_13_gram24_run0Rows.map Grid.ofRows
private theorem box17501_13_gram24_run0_eq : (box17501_13_gram23_left.bind (run row17501Orientation.signs 7 0x5386856281328296926392832130)) = box17501_13_gram24_run0 := by decide +kernel

private theorem box17501_13_gram24_run : box17501_13_gram23_left.bind (run row17501Orientation.signs 7 0x5386856281328296926392832130) = box17501_13_gram24_run0 :=
  box17501_13_gram24_run0_eq

private def box17501_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram24_run0 0 0 3 6 (-129650994827279) false).map Grid.toRows)
private def box17501_13_gram24_left : Option (Grid 12) := box17501_13_gram24_leftRows.map Grid.ofRows
private theorem box17501_13_gram24_left_eq : splitChild? row17501Orientation.signs box17501_13_gram24_run0 0 0 3 6 (-129650994827279) false = box17501_13_gram24_left := by decide +kernel

private def box17501_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram24_run0 0 0 3 6 (-129650994827279) true).map Grid.toRows)
private def box17501_13_gram24_right : Option (Grid 12) := box17501_13_gram24_rightRows.map Grid.ofRows
private theorem box17501_13_gram24_right_eq : splitChild? row17501Orientation.signs box17501_13_gram24_run0 0 0 3 6 (-129650994827279) true = box17501_13_gram24_right := by decide +kernel

private def box17501_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram24_left.bind (run row17501Orientation.signs 20 0xb382b2a787b2ba42a243b28197a573a5a39542539562813243218296928398639263425353624321))).map Grid.toRows)
private def box17501_13_gram25_run0 : Option (Grid 12) := box17501_13_gram25_run0Rows.map Grid.ofRows
private theorem box17501_13_gram25_run0_eq : (box17501_13_gram24_left.bind (run row17501Orientation.signs 20 0xb382b2a787b2ba42a243b28197a573a5a39542539562813243218296928398639263425353624321)) = box17501_13_gram25_run0 := by decide +kernel

private theorem box17501_13_gram25_run : box17501_13_gram24_left.bind (run row17501Orientation.signs 20 0xb382b2a787b2ba42a243b28197a573a5a39542539562813243218296928398639263425353624321) = box17501_13_gram25_run0 :=
  box17501_13_gram25_run0_eq

private def box17501_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram25_run0 0 0 2 3 (33984253655236) false).map Grid.toRows)
private def box17501_13_gram25_left : Option (Grid 12) := box17501_13_gram25_leftRows.map Grid.ofRows
private theorem box17501_13_gram25_left_eq : splitChild? row17501Orientation.signs box17501_13_gram25_run0 0 0 2 3 (33984253655236) false = box17501_13_gram25_left := by decide +kernel

private def box17501_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram25_run0 0 0 2 3 (33984253655236) true).map Grid.toRows)
private def box17501_13_gram25_right : Option (Grid 12) := box17501_13_gram25_rightRows.map Grid.ofRows
private theorem box17501_13_gram25_right_eq : splitChild? row17501Orientation.signs box17501_13_gram25_run0 0 0 2 3 (33984253655236) true = box17501_13_gram25_right := by decide +kernel

private def box17501_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram25_left.bind (run row17501Orientation.signs 29 0x82b4b27373b2b382738287b1b2817120b2a7829673a5ba95a395b5848593b98392634253a243b382b97253628432813271327032b28143212130))).map Grid.toRows)
private def box17501_13_gram26_run0 : Option (Grid 12) := box17501_13_gram26_run0Rows.map Grid.ofRows
private theorem box17501_13_gram26_run0_eq : (box17501_13_gram25_left.bind (run row17501Orientation.signs 29 0x82b4b27373b2b382738287b1b2817120b2a7829673a5ba95a395b5848593b98392634253a243b382b97253628432813271327032b28143212130)) = box17501_13_gram26_run0 := by decide +kernel

private theorem box17501_13_gram26_run : box17501_13_gram25_left.bind (run row17501Orientation.signs 29 0x82b4b27373b2b382738287b1b2817120b2a7829673a5ba95a395b5848593b98392634253a243b382b97253628432813271327032b28143212130) = box17501_13_gram26_run0 :=
  box17501_13_gram26_run0_eq

def box17501_13_gram26 : Tree 12 := .close 29 0x82b4b27373b2b382738287b1b2817120b2a7829673a5ba95a395b5848593b98392634253a243b382b97253628432813271327032b28143212130
private theorem box17501_13_gram26_checked : box17501_13_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram26_run (by decide +kernel)

private def box17501_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram25_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba95b9834253b543a243b972b5328432b32143212130))).map Grid.toRows)
private def box17501_13_gram27_run0 : Option (Grid 12) := box17501_13_gram27_run0Rows.map Grid.ofRows
private theorem box17501_13_gram27_run0_eq : (box17501_13_gram25_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba95b9834253b543a243b972b5328432b32143212130)) = box17501_13_gram27_run0 := by decide +kernel

private theorem box17501_13_gram27_run : box17501_13_gram25_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba95b9834253b543a243b972b5328432b32143212130) = box17501_13_gram27_run0 :=
  box17501_13_gram27_run0_eq

def box17501_13_gram27 : Tree 12 := .close 13 0x42b8b2a7ba95b9834253b543a243b972b5328432b32143212130
private theorem box17501_13_gram27_checked : box17501_13_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram27_run (by decide +kernel)

def box17501_13_gram25 : Tree 12 := .split 20 0xb382b2a787b2ba42a243b28197a573a5a39542539562813243218296928398639263425353624321 2 3 (33984253655236) box17501_13_gram26 box17501_13_gram27
private theorem box17501_13_gram25_checked : box17501_13_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram25_run box17501_13_gram25_left_eq box17501_13_gram25_right_eq box17501_13_gram26_checked box17501_13_gram27_checked

private def box17501_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram24_right.bind (run row17501Orientation.signs 32 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584b9839283b382b972956264528532843264328132b281b287829697a59283a253425387b295628132b2814321b28787968296a395928398639263425353624321))).map Grid.toRows)
private def box17501_13_gram28_run0 : Option (Grid 12) := box17501_13_gram28_run0Rows.map Grid.ofRows
private theorem box17501_13_gram28_run0_eq : (box17501_13_gram24_right.bind (run row17501Orientation.signs 32 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584b9839283b382b972956264528532843264328132b281b287829697a59283a253425387b295628132b2814321b28787968296a395928398639263425353624321)) = box17501_13_gram28_run0 := by decide +kernel

private def box17501_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram28_run0.bind (run row17501Orientation.signs 24 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584))).map Grid.toRows)
private def box17501_13_gram28_run32 : Option (Grid 12) := box17501_13_gram28_run32Rows.map Grid.ofRows
private theorem box17501_13_gram28_run32_eq : (box17501_13_gram28_run0.bind (run row17501Orientation.signs 24 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584)) = box17501_13_gram28_run32 := by decide +kernel

private theorem box17501_13_gram28_run : box17501_13_gram24_right.bind (run row17501Orientation.signs 56 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584b9839283b382b972956264528532843264328132b281b287829697a59283a253425387b295628132b2814321b28787968296a395928398639263425353624321) = box17501_13_gram28_run32 :=
  run_from_eq row17501Orientation.signs 32 24 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584b9839283b382b972956264528532843264328132b281b287829697a59283a253425387b295628132b2814321b28787968296a395928398639263425353624321 box17501_13_gram28_run0_eq (box17501_13_gram28_run32_eq)

def box17501_13_gram28 : Tree 12 := .close 56 0x64526432432142b8b2a7ba95b983b543a243b382ba72b9729562a342b281a2b7b2a7829697a5ba95a395a2954265b584b9839283b382b972956264528532843264328132b281b287829697a59283a253425387b295628132b2814321b28787968296a395928398639263425353624321
private theorem box17501_13_gram28_checked : box17501_13_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram28_run (by decide +kernel)

def box17501_13_gram24 : Tree 12 := .split 7 0x5386856281328296926392832130 3 6 (-129650994827279) box17501_13_gram25 box17501_13_gram28
private theorem box17501_13_gram24_checked : box17501_13_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram24_run box17501_13_gram24_left_eq box17501_13_gram24_right_eq box17501_13_gram25_checked box17501_13_gram28_checked

private def box17501_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram23_right.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421432142309586a395a14385324031432142305320a3955362b2818261403153214321502153206120421081936193916391825162613240314321502140212130))).map Grid.toRows)
private def box17501_13_gram29_run0 : Option (Grid 12) := box17501_13_gram29_run0Rows.map Grid.ofRows
private theorem box17501_13_gram29_run0_eq : (box17501_13_gram23_right.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421432142309586a395a14385324031432142305320a3955362b2818261403153214321502153206120421081936193916391825162613240314321502140212130)) = box17501_13_gram29_run0 := by decide +kernel

private def box17501_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram29_run0.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421))).map Grid.toRows)
private def box17501_13_gram29_run32 : Option (Grid 12) := box17501_13_gram29_run32Rows.map Grid.ofRows
private theorem box17501_13_gram29_run32_eq : (box17501_13_gram29_run0.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421)) = box17501_13_gram29_run32 := by decide +kernel

private def box17501_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram29_run32.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7))).map Grid.toRows)
private def box17501_13_gram29_run64 : Option (Grid 12) := box17501_13_gram29_run64Rows.map Grid.ofRows
private theorem box17501_13_gram29_run64_eq : (box17501_13_gram29_run32.bind (run row17501Orientation.signs 32 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7)) = box17501_13_gram29_run64 := by decide +kernel

private def box17501_13_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram29_run64.bind (run row17501Orientation.signs 17 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b2))).map Grid.toRows)
private def box17501_13_gram29_run96 : Option (Grid 12) := box17501_13_gram29_run96Rows.map Grid.ofRows
private theorem box17501_13_gram29_run96_eq : (box17501_13_gram29_run64.bind (run row17501Orientation.signs 17 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b2)) = box17501_13_gram29_run96 := by decide +kernel

private theorem box17501_13_gram29_run : box17501_13_gram23_right.bind (run row17501Orientation.signs 113 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421432142309586a395a14385324031432142305320a3955362b2818261403153214321502153206120421081936193916391825162613240314321502140212130) = box17501_13_gram29_run96 :=
  run_from_eq row17501Orientation.signs 32 81 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421432142309586a395a14385324031432142305320a3955362b2818261403153214321502153206120421081936193916391825162613240314321502140212130 box17501_13_gram29_run0_eq (run_from_eq row17501Orientation.signs 32 49 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421 box17501_13_gram29_run32_eq (run_from_eq row17501Orientation.signs 32 17 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7 box17501_13_gram29_run64_eq (box17501_13_gram29_run96_eq)))

def box17501_13_gram29 : Tree 12 := .close 113 0x92b892a8a2b792b7b9a7b2a792a7ba95a8b4b5a4a893b9839783b54387b284b2a3b273b2b9a273a2b3827382ba72a342b53282b1b281a241b321a2b7b2a7b1a487b2a182ba72b972ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42b281a241a2b7b2a7a8b4b1a4a182ba72ba42a2414230a2b7b2a7a8b4a182ba72ba428432a2414031842143214230a2b7b2a797a5a395a8b49243a143ba428432a24140318421432142309586a395a14385324031432142305320a3955362b2818261403153214321502153206120421081936193916391825162613240314321502140212130
private theorem box17501_13_gram29_checked : box17501_13_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram29_run (by decide +kernel)

def box17501_13_gram23 : Tree 12 := .split 6 0x516261939180859692839863 2 3 (40286215208145) box17501_13_gram24 box17501_13_gram29
private theorem box17501_13_gram23_checked : box17501_13_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_13_gram23_run box17501_13_gram23_left_eq box17501_13_gram23_right_eq box17501_13_gram24_checked box17501_13_gram29_checked

def box17501_13_gram11 : Tree 12 := .split 3 0x613280322130 3 6 (-140980850685607) box17501_13_gram12 box17501_13_gram23
private theorem box17501_13_gram11_checked : box17501_13_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram11_run box17501_13_gram11_left_eq box17501_13_gram11_right_eq box17501_13_gram12_checked box17501_13_gram23_checked

private def box17501_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_13_gram30_run0 : Option (Grid 12) := box17501_13_gram30_run0Rows.map Grid.ofRows
private theorem box17501_13_gram30_run0_eq : (box17501_13_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_13_gram30_run0 := by decide +kernel

private theorem box17501_13_gram30_run : box17501_13_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_13_gram30_run0 :=
  box17501_13_gram30_run0_eq

def box17501_13_gram30 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_13_gram30_checked : box17501_13_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram30_run (by decide +kernel)

def box17501_13_gram10 : Tree 12 := .split 0 0x0 2 3 (52890138313962) box17501_13_gram11 box17501_13_gram30
theorem box17501_13_gram10_checked : box17501_13_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_13_gram10_run box17501_13_gram10_left_eq box17501_13_gram10_right_eq box17501_13_gram11_checked box17501_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
