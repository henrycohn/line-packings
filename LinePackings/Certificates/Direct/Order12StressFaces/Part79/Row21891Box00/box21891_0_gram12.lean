module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.Bounds

/-! # Gram checks for row 21891 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram0_right.bind (run row21891Orientation.signs 2 0x21302153))).map Grid.toRows)
private def box21891_0_gram12_run0 : Option (Grid 12) := box21891_0_gram12_run0Rows.map Grid.ofRows
private theorem box21891_0_gram12_run0_eq : (box21891_0_gram0_right.bind (run row21891Orientation.signs 2 0x21302153)) = box21891_0_gram12_run0 := by decide +kernel

private theorem box21891_0_gram12_run : box21891_0_gram0_right.bind (run row21891Orientation.signs 2 0x21302153) = box21891_0_gram12_run0 :=
  box21891_0_gram12_run0_eq

private def box21891_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram12_run0 0 0 2 4 (-58975495404958) false).map Grid.toRows)
private def box21891_0_gram12_left : Option (Grid 12) := box21891_0_gram12_leftRows.map Grid.ofRows
private theorem box21891_0_gram12_left_eq : splitChild? row21891Orientation.signs box21891_0_gram12_run0 0 0 2 4 (-58975495404958) false = box21891_0_gram12_left := by decide +kernel

private def box21891_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram12_run0 0 0 2 4 (-58975495404958) true).map Grid.toRows)
private def box21891_0_gram12_right : Option (Grid 12) := box21891_0_gram12_rightRows.map Grid.ofRows
private theorem box21891_0_gram12_right_eq : splitChild? row21891Orientation.signs box21891_0_gram12_run0 0 0 2 4 (-58975495404958) true = box21891_0_gram12_right := by decide +kernel

private def box21891_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram12_left.bind (run row21891Orientation.signs 2 0x70647642))).map Grid.toRows)
private def box21891_0_gram13_run0 : Option (Grid 12) := box21891_0_gram13_run0Rows.map Grid.ofRows
private theorem box21891_0_gram13_run0_eq : (box21891_0_gram12_left.bind (run row21891Orientation.signs 2 0x70647642)) = box21891_0_gram13_run0 := by decide +kernel

private theorem box21891_0_gram13_run : box21891_0_gram12_left.bind (run row21891Orientation.signs 2 0x70647642) = box21891_0_gram13_run0 :=
  box21891_0_gram13_run0_eq

private def box21891_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram13_run0 0 0 1 2 (76634095005883) false).map Grid.toRows)
private def box21891_0_gram13_left : Option (Grid 12) := box21891_0_gram13_leftRows.map Grid.ofRows
private theorem box21891_0_gram13_left_eq : splitChild? row21891Orientation.signs box21891_0_gram13_run0 0 0 1 2 (76634095005883) false = box21891_0_gram13_left := by decide +kernel

private def box21891_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram13_run0 0 0 1 2 (76634095005883) true).map Grid.toRows)
private def box21891_0_gram13_right : Option (Grid 12) := box21891_0_gram13_rightRows.map Grid.ofRows
private theorem box21891_0_gram13_right_eq : splitChild? row21891Orientation.signs box21891_0_gram13_run0 0 0 1 2 (76634095005883) true = box21891_0_gram13_right := by decide +kernel

private def box21891_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram13_left.bind (run row21891Orientation.signs 18 0x321021535321215332102153a34153214321321021535321953032102153532150213210))).map Grid.toRows)
private def box21891_0_gram14_run0 : Option (Grid 12) := box21891_0_gram14_run0Rows.map Grid.ofRows
private theorem box21891_0_gram14_run0_eq : (box21891_0_gram13_left.bind (run row21891Orientation.signs 18 0x321021535321215332102153a34153214321321021535321953032102153532150213210)) = box21891_0_gram14_run0 := by decide +kernel

private theorem box21891_0_gram14_run : box21891_0_gram13_left.bind (run row21891Orientation.signs 18 0x321021535321215332102153a34153214321321021535321953032102153532150213210) = box21891_0_gram14_run0 :=
  box21891_0_gram14_run0_eq

private def box21891_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram14_run0 0 0 2 4 (-81658304070482) false).map Grid.toRows)
private def box21891_0_gram14_left : Option (Grid 12) := box21891_0_gram14_leftRows.map Grid.ofRows
private theorem box21891_0_gram14_left_eq : splitChild? row21891Orientation.signs box21891_0_gram14_run0 0 0 2 4 (-81658304070482) false = box21891_0_gram14_left := by decide +kernel

private def box21891_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram14_run0 0 0 2 4 (-81658304070482) true).map Grid.toRows)
private def box21891_0_gram14_right : Option (Grid 12) := box21891_0_gram14_rightRows.map Grid.ofRows
private theorem box21891_0_gram14_right_eq : splitChild? row21891Orientation.signs box21891_0_gram14_run0 0 0 2 4 (-81658304070482) true = box21891_0_gram14_right := by decide +kernel

private def box21891_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram14_left.bind (run row21891Orientation.signs 32 0x853281328271813282718132827181328271a94071646172813282717164617281328271946071646172813282714051543281328271716461727164617281328271716461726142a0517164617260727642a142a042))).map Grid.toRows)
private def box21891_0_gram15_run0 : Option (Grid 12) := box21891_0_gram15_run0Rows.map Grid.ofRows
private theorem box21891_0_gram15_run0_eq : (box21891_0_gram14_left.bind (run row21891Orientation.signs 32 0x853281328271813282718132827181328271a94071646172813282717164617281328271946071646172813282714051543281328271716461727164617281328271716461726142a0517164617260727642a142a042)) = box21891_0_gram15_run0 := by decide +kernel

private def box21891_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram15_run0.bind (run row21891Orientation.signs 11 0x853281328271813282718132827181328271a9407164))).map Grid.toRows)
private def box21891_0_gram15_run32 : Option (Grid 12) := box21891_0_gram15_run32Rows.map Grid.ofRows
private theorem box21891_0_gram15_run32_eq : (box21891_0_gram15_run0.bind (run row21891Orientation.signs 11 0x853281328271813282718132827181328271a9407164)) = box21891_0_gram15_run32 := by decide +kernel

private theorem box21891_0_gram15_run : box21891_0_gram14_left.bind (run row21891Orientation.signs 43 0x853281328271813282718132827181328271a94071646172813282717164617281328271946071646172813282714051543281328271716461727164617281328271716461726142a0517164617260727642a142a042) = box21891_0_gram15_run32 :=
  run_from_eq row21891Orientation.signs 32 11 0x853281328271813282718132827181328271a94071646172813282717164617281328271946071646172813282714051543281328271716461727164617281328271716461726142a0517164617260727642a142a042 box21891_0_gram15_run0_eq (box21891_0_gram15_run32_eq)

private def box21891_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram15_run32 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21891_0_gram15_left : Option (Grid 12) := box21891_0_gram15_leftRows.map Grid.ofRows
private theorem box21891_0_gram15_left_eq : splitChild? row21891Orientation.signs box21891_0_gram15_run32 0 0 1 2 (60820908172956) false = box21891_0_gram15_left := by decide +kernel

private def box21891_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram15_run32 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21891_0_gram15_right : Option (Grid 12) := box21891_0_gram15_rightRows.map Grid.ofRows
private theorem box21891_0_gram15_right_eq : splitChild? row21891Orientation.signs box21891_0_gram15_run32 0 0 1 2 (60820908172956) true = box21891_0_gram15_right := by decide +kernel

private def box21891_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram15_left.bind (run row21891Orientation.signs 32 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098baa9b87164a854a154a05498532153954392439043617260726142853275328432543281328271a8514351325140515431a8218521542173215321432170215021))).map Grid.toRows)
private def box21891_0_gram16_run0 : Option (Grid 12) := box21891_0_gram16_run0Rows.map Grid.ofRows
private theorem box21891_0_gram16_run0_eq : (box21891_0_gram15_left.bind (run row21891Orientation.signs 32 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098baa9b87164a854a154a05498532153954392439043617260726142853275328432543281328271a8514351325140515431a8218521542173215321432170215021)) = box21891_0_gram16_run0 := by decide +kernel

private def box21891_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram16_run0.bind (run row21891Orientation.signs 27 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098ba))).map Grid.toRows)
private def box21891_0_gram16_run32 : Option (Grid 12) := box21891_0_gram16_run32Rows.map Grid.ofRows
private theorem box21891_0_gram16_run32_eq : (box21891_0_gram16_run0.bind (run row21891Orientation.signs 27 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098ba)) = box21891_0_gram16_run32 := by decide +kernel

private theorem box21891_0_gram16_run : box21891_0_gram15_left.bind (run row21891Orientation.signs 59 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098baa9b87164a854a154a05498532153954392439043617260726142853275328432543281328271a8514351325140515431a8218521542173215321432170215021) = box21891_0_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 27 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098baa9b87164a854a154a05498532153954392439043617260726142853275328432543281328271a8514351325140515431a8218521542173215321432170215021 box21891_0_gram16_run0_eq (box21891_0_gram16_run32_eq)

def box21891_0_gram16 : Tree 12 := .close 59 0xa9b8a974a854a75497839853a7539543a38297628532753284328271a75143515421a32173215321432194602150a2409240321098baa9b87164a854a154a05498532153954392439043617260726142853275328432543281328271a8514351325140515431a8218521542173215321432170215021
private theorem box21891_0_gram16_checked : box21891_0_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram16_run (by decide +kernel)

private def box21891_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram15_right.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a851a94098baa8b9a9b890839762853281328032978198718271a8519460a940924071649143617260729762853281328271a051a821946092407164924390436172a142614281324051542153214321702150213210))).map Grid.toRows)
private def box21891_0_gram17_run0 : Option (Grid 12) := box21891_0_gram17_run0Rows.map Grid.ofRows
private theorem box21891_0_gram17_run0_eq : (box21891_0_gram15_right.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a851a94098baa8b9a9b890839762853281328032978198718271a8519460a940924071649143617260729762853281328271a051a821946092407164924390436172a142614281324051542153214321702150213210)) = box21891_0_gram17_run0 := by decide +kernel

private def box21891_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram17_run0.bind (run row21891Orientation.signs 14 0xa8b9a9b89871a851a94098baa8b9a9b8908397628532813280329781))).map Grid.toRows)
private def box21891_0_gram17_run32 : Option (Grid 12) := box21891_0_gram17_run32Rows.map Grid.ofRows
private theorem box21891_0_gram17_run32_eq : (box21891_0_gram17_run0.bind (run row21891Orientation.signs 14 0xa8b9a9b89871a851a94098baa8b9a9b8908397628532813280329781)) = box21891_0_gram17_run32 := by decide +kernel

private theorem box21891_0_gram17_run : box21891_0_gram15_right.bind (run row21891Orientation.signs 46 0xa8b9a9b89871a851a94098baa8b9a9b890839762853281328032978198718271a8519460a940924071649143617260729762853281328271a051a821946092407164924390436172a142614281324051542153214321702150213210) = box21891_0_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0xa8b9a9b89871a851a94098baa8b9a9b890839762853281328032978198718271a8519460a940924071649143617260729762853281328271a051a821946092407164924390436172a142614281324051542153214321702150213210 box21891_0_gram17_run0_eq (box21891_0_gram17_run32_eq)

def box21891_0_gram17 : Tree 12 := .close 46 0xa8b9a9b89871a851a94098baa8b9a9b890839762853281328032978198718271a8519460a940924071649143617260729762853281328271a051a821946092407164924390436172a142614281324051542153214321702150213210
private theorem box21891_0_gram17_checked : box21891_0_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram17_run (by decide +kernel)

def box21891_0_gram15 : Tree 12 := .split 43 0x853281328271813282718132827181328271a94071646172813282717164617281328271946071646172813282714051543281328271716461727164617281328271716461726142a0517164617260727642a142a042 1 2 (60820908172956) box21891_0_gram16 box21891_0_gram17
private theorem box21891_0_gram15_checked : box21891_0_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram15_run box21891_0_gram15_left_eq box21891_0_gram15_right_eq box21891_0_gram16_checked box21891_0_gram17_checked

private def box21891_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram14_right.bind (run row21891Orientation.signs 18 0x9460a940a0659043a051654194607164a154904361424351405161727642a04254324321))).map Grid.toRows)
private def box21891_0_gram18_run0 : Option (Grid 12) := box21891_0_gram18_run0Rows.map Grid.ofRows
private theorem box21891_0_gram18_run0_eq : (box21891_0_gram14_right.bind (run row21891Orientation.signs 18 0x9460a940a0659043a051654194607164a154904361424351405161727642a04254324321)) = box21891_0_gram18_run0 := by decide +kernel

private theorem box21891_0_gram18_run : box21891_0_gram14_right.bind (run row21891Orientation.signs 18 0x9460a940a0659043a051654194607164a154904361424351405161727642a04254324321) = box21891_0_gram18_run0 :=
  box21891_0_gram18_run0_eq

private def box21891_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram18_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21891_0_gram18_left : Option (Grid 12) := box21891_0_gram18_leftRows.map Grid.ofRows
private theorem box21891_0_gram18_left_eq : splitChild? row21891Orientation.signs box21891_0_gram18_run0 0 0 1 2 (60820908172956) false = box21891_0_gram18_left := by decide +kernel

private def box21891_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram18_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21891_0_gram18_right : Option (Grid 12) := box21891_0_gram18_rightRows.map Grid.ofRows
private theorem box21891_0_gram18_right_eq : splitChild? row21891Orientation.signs box21891_0_gram18_run0 0 0 1 2 (60820908172956) true = box21891_0_gram18_right := by decide +kernel

private def box21891_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram18_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a865a0658674849398539543904360727042853284328271435140516541543154215321432194602150a640321098baa865a06586747164a0542153904360726142853284325432813282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21891_0_gram19_run0 : Option (Grid 12) := box21891_0_gram19_run0Rows.map Grid.ofRows
private theorem box21891_0_gram19_run0_eq : (box21891_0_gram18_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a865a0658674849398539543904360727042853284328271435140516541543154215321432194602150a640321098baa865a06586747164a0542153904360726142853284325432813282714351325140516541543154215321432170215021)) = box21891_0_gram19_run0 := by decide +kernel

private def box21891_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram19_run0.bind (run row21891Orientation.signs 18 0x40a9a9b8a865a06586748493985395439043607270428532843282714351405165415431))).map Grid.toRows)
private def box21891_0_gram19_run32 : Option (Grid 12) := box21891_0_gram19_run32Rows.map Grid.ofRows
private theorem box21891_0_gram19_run32_eq : (box21891_0_gram19_run0.bind (run row21891Orientation.signs 18 0x40a9a9b8a865a06586748493985395439043607270428532843282714351405165415431)) = box21891_0_gram19_run32 := by decide +kernel

private theorem box21891_0_gram19_run : box21891_0_gram18_left.bind (run row21891Orientation.signs 50 0x40a9a9b8a865a0658674849398539543904360727042853284328271435140516541543154215321432194602150a640321098baa865a06586747164a0542153904360726142853284325432813282714351325140516541543154215321432170215021) = box21891_0_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0x40a9a9b8a865a0658674849398539543904360727042853284328271435140516541543154215321432194602150a640321098baa865a06586747164a0542153904360726142853284325432813282714351325140516541543154215321432170215021 box21891_0_gram19_run0_eq (box21891_0_gram19_run32_eq)

def box21891_0_gram19 : Tree 12 := .close 50 0x40a9a9b8a865a0658674849398539543904360727042853284328271435140516541543154215321432194602150a640321098baa865a06586747164a0542153904360726142853284325432813282714351325140516541543154215321432170215021
private theorem box21891_0_gram19_checked : box21891_0_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram19_run (by decide +kernel)

private def box21891_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram18_right.bind (run row21891Orientation.signs 32 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265a0658674924391439043976285328432813282716541a8219460a940924084307164a154a054924390436342a142614280328271405154215321432150213210))).map Grid.toRows)
private def box21891_0_gram20_run0 : Option (Grid 12) := box21891_0_gram20_run0Rows.map Grid.ofRows
private theorem box21891_0_gram20_run0_eq : (box21891_0_gram18_right.bind (run row21891Orientation.signs 32 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265a0658674924391439043976285328432813282716541a8219460a940924084307164a154a054924390436342a142614280328271405154215321432150213210)) = box21891_0_gram20_run0 := by decide +kernel

private def box21891_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram20_run0.bind (run row21891Orientation.signs 32 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265))).map Grid.toRows)
private def box21891_0_gram20_run32 : Option (Grid 12) := box21891_0_gram20_run32Rows.map Grid.ofRows
private theorem box21891_0_gram20_run32_eq : (box21891_0_gram20_run0.bind (run row21891Orientation.signs 32 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265)) = box21891_0_gram20_run32 := by decide +kernel

private def box21891_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram20_run32.bind (run row21891Orientation.signs 1 0xa382))).map Grid.toRows)
private def box21891_0_gram20_run64 : Option (Grid 12) := box21891_0_gram20_run64Rows.map Grid.ofRows
private theorem box21891_0_gram20_run64_eq : (box21891_0_gram20_run32.bind (run row21891Orientation.signs 1 0xa382)) = box21891_0_gram20_run64 := by decide +kernel

private theorem box21891_0_gram20_run : box21891_0_gram18_right.bind (run row21891Orientation.signs 65 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265a0658674924391439043976285328432813282716541a8219460a940924084307164a154a054924390436342a142614280328271405154215321432150213210) = box21891_0_gram20_run64 :=
  run_from_eq row21891Orientation.signs 32 33 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265a0658674924391439043976285328432813282716541a8219460a940924084307164a154a054924390436342a142614280328271405154215321432150213210 box21891_0_gram20_run0_eq (run_from_eq row21891Orientation.signs 32 1 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265 box21891_0_gram20_run32_eq (box21891_0_gram20_run64_eq))

def box21891_0_gram20 : Tree 12 := .close 65 0xa382a352a2818271a8b9a3b9a9b8b398a86586938532813298718271a94098baa8b9a9b6a86586749762853284328132987182719460a940924098bab6a9a865a265a0658674924391439043976285328432813282716541a8219460a940924084307164a154a054924390436342a142614280328271405154215321432150213210
private theorem box21891_0_gram20_checked : box21891_0_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram20_run (by decide +kernel)

def box21891_0_gram18 : Tree 12 := .split 18 0x9460a940a0659043a051654194607164a154904361424351405161727642a04254324321 1 2 (60820908172956) box21891_0_gram19 box21891_0_gram20
private theorem box21891_0_gram18_checked : box21891_0_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram18_run box21891_0_gram18_left_eq box21891_0_gram18_right_eq box21891_0_gram19_checked box21891_0_gram20_checked

def box21891_0_gram14 : Tree 12 := .split 18 0x321021535321215332102153a34153214321321021535321953032102153532150213210 2 4 (-81658304070482) box21891_0_gram15 box21891_0_gram18
private theorem box21891_0_gram14_checked : box21891_0_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram14_run box21891_0_gram14_left_eq box21891_0_gram14_right_eq box21891_0_gram15_checked box21891_0_gram18_checked

private def box21891_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram13_right.bind (run row21891Orientation.signs 23 0x321075325432a0518231732153214321502121303210213032102130321021303210437221303210a14221303210))).map Grid.toRows)
private def box21891_0_gram21_run0 : Option (Grid 12) := box21891_0_gram21_run0Rows.map Grid.ofRows
private theorem box21891_0_gram21_run0_eq : (box21891_0_gram13_right.bind (run row21891Orientation.signs 23 0x321075325432a0518231732153214321502121303210213032102130321021303210437221303210a14221303210)) = box21891_0_gram21_run0 := by decide +kernel

private theorem box21891_0_gram21_run : box21891_0_gram13_right.bind (run row21891Orientation.signs 23 0x321075325432a0518231732153214321502121303210213032102130321021303210437221303210a14221303210) = box21891_0_gram21_run0 :=
  box21891_0_gram21_run0_eq

private def box21891_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram21_run0 0 0 2 4 (-81658304070482) false).map Grid.toRows)
private def box21891_0_gram21_left : Option (Grid 12) := box21891_0_gram21_leftRows.map Grid.ofRows
private theorem box21891_0_gram21_left_eq : splitChild? row21891Orientation.signs box21891_0_gram21_run0 0 0 2 4 (-81658304070482) false = box21891_0_gram21_left := by decide +kernel

private def box21891_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram21_run0 0 0 2 4 (-81658304070482) true).map Grid.toRows)
private def box21891_0_gram21_right : Option (Grid 12) := box21891_0_gram21_rightRows.map Grid.ofRows
private theorem box21891_0_gram21_right_eq : splitChild? row21891Orientation.signs box21891_0_gram21_run0 0 0 2 4 (-81658304070482) true = box21891_0_gram21_right := by decide +kernel

private def box21891_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram21_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321))).map Grid.toRows)
private def box21891_0_gram22_run0 : Option (Grid 12) := box21891_0_gram22_run0Rows.map Grid.ofRows
private theorem box21891_0_gram22_run0_eq : (box21891_0_gram21_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321)) = box21891_0_gram22_run0 := by decide +kernel

private theorem box21891_0_gram22_run : box21891_0_gram21_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321) = box21891_0_gram22_run0 :=
  box21891_0_gram22_run0_eq

private def box21891_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram22_run0 0 0 2 4 (-92999708403244) false).map Grid.toRows)
private def box21891_0_gram22_left : Option (Grid 12) := box21891_0_gram22_leftRows.map Grid.ofRows
private theorem box21891_0_gram22_left_eq : splitChild? row21891Orientation.signs box21891_0_gram22_run0 0 0 2 4 (-92999708403244) false = box21891_0_gram22_left := by decide +kernel

private def box21891_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram22_run0 0 0 2 4 (-92999708403244) true).map Grid.toRows)
private def box21891_0_gram22_right : Option (Grid 12) := box21891_0_gram22_rightRows.map Grid.ofRows
private theorem box21891_0_gram22_right_eq : splitChild? row21891Orientation.signs box21891_0_gram22_run0 0 0 2 4 (-92999708403244) true = box21891_0_gram22_right := by decide +kernel

private def box21891_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram22_left.bind (run row21891Orientation.signs 29 0x9076978198baa8b9a9b871649871a8216190a96097609160a6409163a25363726172607297627642a342a1427142a0427042a341403143219240))).map Grid.toRows)
private def box21891_0_gram23_run0 : Option (Grid 12) := box21891_0_gram23_run0Rows.map Grid.ofRows
private theorem box21891_0_gram23_run0_eq : (box21891_0_gram22_left.bind (run row21891Orientation.signs 29 0x9076978198baa8b9a9b871649871a8216190a96097609160a6409163a25363726172607297627642a342a1427142a0427042a341403143219240)) = box21891_0_gram23_run0 := by decide +kernel

private theorem box21891_0_gram23_run : box21891_0_gram22_left.bind (run row21891Orientation.signs 29 0x9076978198baa8b9a9b871649871a8216190a96097609160a6409163a25363726172607297627642a342a1427142a0427042a341403143219240) = box21891_0_gram23_run0 :=
  box21891_0_gram23_run0_eq

def box21891_0_gram23 : Tree 12 := .close 29 0x9076978198baa8b9a9b871649871a8216190a96097609160a6409163a25363726172607297627642a342a1427142a0427042a341403143219240
private theorem box21891_0_gram23_checked : box21891_0_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram23_run (by decide +kernel)

private def box21891_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b89871a860a94098baa8b9a9b671648693914397626142a83298718271a96097609460a640924071649163a25363726172607297627642a342734271426142a04270424051a341542143219240))).map Grid.toRows)
private def box21891_0_gram24_run0 : Option (Grid 12) := box21891_0_gram24_run0Rows.map Grid.ofRows
private theorem box21891_0_gram24_run0_eq : (box21891_0_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b89871a860a94098baa8b9a9b671648693914397626142a83298718271a96097609460a640924071649163a25363726172607297627642a342734271426142a04270424051a341542143219240)) = box21891_0_gram24_run0 := by decide +kernel

private def box21891_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram24_run0.bind (run row21891Orientation.signs 9 0x98baa8b9a9b89871a860a94098baa8b9a9b6))).map Grid.toRows)
private def box21891_0_gram24_run32 : Option (Grid 12) := box21891_0_gram24_run32Rows.map Grid.ofRows
private theorem box21891_0_gram24_run32_eq : (box21891_0_gram24_run0.bind (run row21891Orientation.signs 9 0x98baa8b9a9b89871a860a94098baa8b9a9b6)) = box21891_0_gram24_run32 := by decide +kernel

private theorem box21891_0_gram24_run : box21891_0_gram22_right.bind (run row21891Orientation.signs 41 0x98baa8b9a9b89871a860a94098baa8b9a9b671648693914397626142a83298718271a96097609460a640924071649163a25363726172607297627642a342734271426142a04270424051a341542143219240) = box21891_0_gram24_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0x98baa8b9a9b89871a860a94098baa8b9a9b671648693914397626142a83298718271a96097609460a640924071649163a25363726172607297627642a342734271426142a04270424051a341542143219240 box21891_0_gram24_run0_eq (box21891_0_gram24_run32_eq)

def box21891_0_gram24 : Tree 12 := .close 41 0x98baa8b9a9b89871a860a94098baa8b9a9b671648693914397626142a83298718271a96097609460a640924071649163a25363726172607297627642a342734271426142a04270424051a341542143219240
private theorem box21891_0_gram24_checked : box21891_0_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram24_run (by decide +kernel)

def box21891_0_gram22 : Tree 12 := .split 11 0xb6a9a940a051946060727642a142a042704240314321 2 4 (-92999708403244) box21891_0_gram23 box21891_0_gram24
private theorem box21891_0_gram22_checked : box21891_0_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram22_run box21891_0_gram22_left_eq box21891_0_gram22_right_eq box21891_0_gram23_checked box21891_0_gram24_checked

private def box21891_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram21_right.bind (run row21891Orientation.signs 26 0xa9b6b6a9a9b6b6a9a9b6b6a9a9b681328271b6a9a9b681328271b6a9a94071646142813282719460617276427142a04240515421))).map Grid.toRows)
private def box21891_0_gram25_run0 : Option (Grid 12) := box21891_0_gram25_run0Rows.map Grid.ofRows
private theorem box21891_0_gram25_run0_eq : (box21891_0_gram21_right.bind (run row21891Orientation.signs 26 0xa9b6b6a9a9b6b6a9a9b6b6a9a9b681328271b6a9a9b681328271b6a9a94071646142813282719460617276427142a04240515421)) = box21891_0_gram25_run0 := by decide +kernel

private theorem box21891_0_gram25_run : box21891_0_gram21_right.bind (run row21891Orientation.signs 26 0xa9b6b6a9a9b6b6a9a9b6b6a9a9b681328271b6a9a9b681328271b6a9a94071646142813282719460617276427142a04240515421) = box21891_0_gram25_run0 :=
  box21891_0_gram25_run0_eq

private def box21891_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram25_run0 0 0 2 4 (-70316899737720) false).map Grid.toRows)
private def box21891_0_gram25_left : Option (Grid 12) := box21891_0_gram25_leftRows.map Grid.ofRows
private theorem box21891_0_gram25_left_eq : splitChild? row21891Orientation.signs box21891_0_gram25_run0 0 0 2 4 (-70316899737720) false = box21891_0_gram25_left := by decide +kernel

private def box21891_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram25_run0 0 0 2 4 (-70316899737720) true).map Grid.toRows)
private def box21891_0_gram25_right : Option (Grid 12) := box21891_0_gram25_rightRows.map Grid.ofRows
private theorem box21891_0_gram25_right_eq : splitChild? row21891Orientation.signs box21891_0_gram25_run0 0 0 2 4 (-70316899737720) true = box21891_0_gram25_right := by decide +kernel

private def box21891_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram25_left.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b8a086869390839871867198baa8b9a9b6869397629871a8218021a940a2409240b6a9914397628271a0519460a94092407164a15476426342a1426142a0426042405154214321))).map Grid.toRows)
private def box21891_0_gram26_run0 : Option (Grid 12) := box21891_0_gram26_run0Rows.map Grid.ofRows
private theorem box21891_0_gram26_run0_eq : (box21891_0_gram25_left.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b8a086869390839871867198baa8b9a9b6869397629871a8218021a940a2409240b6a9914397628271a0519460a94092407164a15476426342a1426142a0426042405154214321)) = box21891_0_gram26_run0 := by decide +kernel

private def box21891_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram26_run0.bind (run row21891Orientation.signs 9 0x86a08690a64098baa8b9a9b8a08686939083))).map Grid.toRows)
private def box21891_0_gram26_run32 : Option (Grid 12) := box21891_0_gram26_run32Rows.map Grid.ofRows
private theorem box21891_0_gram26_run32_eq : (box21891_0_gram26_run0.bind (run row21891Orientation.signs 9 0x86a08690a64098baa8b9a9b8a08686939083)) = box21891_0_gram26_run32 := by decide +kernel

private theorem box21891_0_gram26_run : box21891_0_gram25_left.bind (run row21891Orientation.signs 41 0x86a08690a64098baa8b9a9b8a086869390839871867198baa8b9a9b6869397629871a8218021a940a2409240b6a9914397628271a0519460a94092407164a15476426342a1426142a0426042405154214321) = box21891_0_gram26_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0x86a08690a64098baa8b9a9b8a086869390839871867198baa8b9a9b6869397629871a8218021a940a2409240b6a9914397628271a0519460a94092407164a15476426342a1426142a0426042405154214321 box21891_0_gram26_run0_eq (box21891_0_gram26_run32_eq)

def box21891_0_gram26 : Tree 12 := .close 41 0x86a08690a64098baa8b9a9b8a086869390839871867198baa8b9a9b6869397629871a8218021a940a2409240b6a9914397628271a0519460a94092407164a15476426342a1426142a0426042405154214321
private theorem box21891_0_gram26_checked : box21891_0_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram26_run (by decide +kernel)

private def box21891_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram25_right.bind (run row21891Orientation.signs 32 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9a154a05491439043607297627042543281325371827140519460a940924086747164a0549243904363726072764273426142a042704284325432405154214321))).map Grid.toRows)
private def box21891_0_gram27_run0 : Option (Grid 12) := box21891_0_gram27_run0Rows.map Grid.ofRows
private theorem box21891_0_gram27_run0_eq : (box21891_0_gram25_right.bind (run row21891Orientation.signs 32 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9a154a05491439043607297627042543281325371827140519460a940924086747164a0549243904363726072764273426142a042704284325432405154214321)) = box21891_0_gram27_run0 := by decide +kernel

private def box21891_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram27_run0.bind (run row21891Orientation.signs 32 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9))).map Grid.toRows)
private def box21891_0_gram27_run32 : Option (Grid 12) := box21891_0_gram27_run32Rows.map Grid.ofRows
private theorem box21891_0_gram27_run32_eq : (box21891_0_gram27_run0.bind (run row21891Orientation.signs 32 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9)) = box21891_0_gram27_run32 := by decide +kernel

private def box21891_0_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram27_run32.bind (run row21891Orientation.signs 2 0xa742a781))).map Grid.toRows)
private def box21891_0_gram27_run64 : Option (Grid 12) := box21891_0_gram27_run64Rows.map Grid.ofRows
private theorem box21891_0_gram27_run64_eq : (box21891_0_gram27_run32.bind (run row21891Orientation.signs 2 0xa742a781)) = box21891_0_gram27_run64 := by decide +kernel

private theorem box21891_0_gram27_run : box21891_0_gram25_right.bind (run row21891Orientation.signs 66 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9a154a05491439043607297627042543281325371827140519460a940924086747164a0549243904363726072764273426142a042704284325432405154214321) = box21891_0_gram27_run64 :=
  run_from_eq row21891Orientation.signs 32 34 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9a154a05491439043607297627042543281325371827140519460a940924086747164a0549243904363726072764273426142a042704284325432405154214321 box21891_0_gram27_run0_eq (run_from_eq row21891Orientation.signs 32 2 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9 box21891_0_gram27_run32_eq (box21891_0_gram27_run64_eq))

def box21891_0_gram27 : Tree 12 := .close 66 0xa742a781a281a751a251a860a8b9a9b8a186a86586938532987186718571a94098baa8b9a9b6914390439762813298718271a05140516541a8219460a940a2409240b6a9a154a05491439043607297627042543281325371827140519460a940924086747164a0549243904363726072764273426142a042704284325432405154214321
private theorem box21891_0_gram27_checked : box21891_0_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram27_run (by decide +kernel)

def box21891_0_gram25 : Tree 12 := .split 26 0xa9b6b6a9a9b6b6a9a9b6b6a9a9b681328271b6a9a9b681328271b6a9a94071646142813282719460617276427142a04240515421 2 4 (-70316899737720) box21891_0_gram26 box21891_0_gram27
private theorem box21891_0_gram25_checked : box21891_0_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram25_run box21891_0_gram25_left_eq box21891_0_gram25_right_eq box21891_0_gram26_checked box21891_0_gram27_checked

def box21891_0_gram21 : Tree 12 := .split 23 0x321075325432a0518231732153214321502121303210213032102130321021303210437221303210a14221303210 2 4 (-81658304070482) box21891_0_gram22 box21891_0_gram25
private theorem box21891_0_gram21_checked : box21891_0_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram21_run box21891_0_gram21_left_eq box21891_0_gram21_right_eq box21891_0_gram22_checked box21891_0_gram25_checked

def box21891_0_gram13 : Tree 12 := .split 2 0x70647642 1 2 (76634095005883) box21891_0_gram14 box21891_0_gram21
private theorem box21891_0_gram13_checked : box21891_0_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram13_run box21891_0_gram13_left_eq box21891_0_gram13_right_eq box21891_0_gram14_checked box21891_0_gram21_checked

private def box21891_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_0_gram28_run0 : Option (Grid 12) := box21891_0_gram28_run0Rows.map Grid.ofRows
private theorem box21891_0_gram28_run0_eq : (box21891_0_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_0_gram28_run0 := by decide +kernel

private theorem box21891_0_gram28_run : box21891_0_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_0_gram28_run0 :=
  box21891_0_gram28_run0_eq

def box21891_0_gram28 : Tree 12 := .close 3 0x764242767642
private theorem box21891_0_gram28_checked : box21891_0_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram28_run (by decide +kernel)

def box21891_0_gram12 : Tree 12 := .split 2 0x21302153 2 4 (-58975495404958) box21891_0_gram13 box21891_0_gram28
theorem box21891_0_gram12_checked : box21891_0_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram12_run box21891_0_gram12_left_eq box21891_0_gram12_right_eq box21891_0_gram13_checked box21891_0_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
