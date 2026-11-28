module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

/-! # Gram checks for row 27516 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_4_gram54_run0 : Option (Grid 12) := box27516_4_gram54_run0Rows.map Grid.ofRows
private theorem box27516_4_gram54_run0_eq : (box27516_4_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_4_gram54_run0 := by decide +kernel

private theorem box27516_4_gram54_run : box27516_4_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_4_gram54_run0 :=
  box27516_4_gram54_run0_eq

private def box27516_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram54_run0 0 0 5 9 (-60719668733512) false).map Grid.toRows)
private def box27516_4_gram54_left : Option (Grid 12) := box27516_4_gram54_leftRows.map Grid.ofRows
private theorem box27516_4_gram54_left_eq : splitChild? row27516Orientation.signs box27516_4_gram54_run0 0 0 5 9 (-60719668733512) false = box27516_4_gram54_left := by decide +kernel

private def box27516_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram54_run0 0 0 5 9 (-60719668733512) true).map Grid.toRows)
private def box27516_4_gram54_right : Option (Grid 12) := box27516_4_gram54_rightRows.map Grid.ofRows
private theorem box27516_4_gram54_right_eq : splitChild? row27516Orientation.signs box27516_4_gram54_run0 0 0 5 9 (-60719668733512) true = box27516_4_gram54_right := by decide +kernel

private def box27516_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram54_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_4_gram55_run0 : Option (Grid 12) := box27516_4_gram55_run0Rows.map Grid.ofRows
private theorem box27516_4_gram55_run0_eq : (box27516_4_gram54_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_4_gram55_run0 := by decide +kernel

private theorem box27516_4_gram55_run : box27516_4_gram54_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_4_gram55_run0 :=
  box27516_4_gram55_run0_eq

private def box27516_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram55_run0 0 0 1 9 (153605889195070) false).map Grid.toRows)
private def box27516_4_gram55_left : Option (Grid 12) := box27516_4_gram55_leftRows.map Grid.ofRows
private theorem box27516_4_gram55_left_eq : splitChild? row27516Orientation.signs box27516_4_gram55_run0 0 0 1 9 (153605889195070) false = box27516_4_gram55_left := by decide +kernel

private def box27516_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram55_run0 0 0 1 9 (153605889195070) true).map Grid.toRows)
private def box27516_4_gram55_right : Option (Grid 12) := box27516_4_gram55_rightRows.map Grid.ofRows
private theorem box27516_4_gram55_right_eq : splitChild? row27516Orientation.signs box27516_4_gram55_run0 0 0 1 9 (153605889195070) true = box27516_4_gram55_right := by decide +kernel

private def box27516_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram55_left.bind (run row27516Orientation.signs 32 0x602187902160974082a770627341602187902160974076406120609470624031602121607640612063946094438180314031602121607194619460948193804343919031))).map Grid.toRows)
private def box27516_4_gram56_run0 : Option (Grid 12) := box27516_4_gram56_run0Rows.map Grid.ofRows
private theorem box27516_4_gram56_run0_eq : (box27516_4_gram55_left.bind (run row27516Orientation.signs 32 0x602187902160974082a770627341602187902160974076406120609470624031602121607640612063946094438180314031602121607194619460948193804343919031)) = box27516_4_gram56_run0 := by decide +kernel

private def box27516_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram56_run0.bind (run row27516Orientation.signs 2 0x60218790))).map Grid.toRows)
private def box27516_4_gram56_run32 : Option (Grid 12) := box27516_4_gram56_run32Rows.map Grid.ofRows
private theorem box27516_4_gram56_run32_eq : (box27516_4_gram56_run0.bind (run row27516Orientation.signs 2 0x60218790)) = box27516_4_gram56_run32 := by decide +kernel

private theorem box27516_4_gram56_run : box27516_4_gram55_left.bind (run row27516Orientation.signs 34 0x602187902160974082a770627341602187902160974076406120609470624031602121607640612063946094438180314031602121607194619460948193804343919031) = box27516_4_gram56_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x602187902160974082a770627341602187902160974076406120609470624031602121607640612063946094438180314031602121607194619460948193804343919031 box27516_4_gram56_run0_eq (box27516_4_gram56_run32_eq)

private def box27516_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram56_run32 0 0 5 9 (-82127033136313) false).map Grid.toRows)
private def box27516_4_gram56_left : Option (Grid 12) := box27516_4_gram56_leftRows.map Grid.ofRows
private theorem box27516_4_gram56_left_eq : splitChild? row27516Orientation.signs box27516_4_gram56_run32 0 0 5 9 (-82127033136313) false = box27516_4_gram56_left := by decide +kernel

private def box27516_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram56_run32 0 0 5 9 (-82127033136313) true).map Grid.toRows)
private def box27516_4_gram56_right : Option (Grid 12) := box27516_4_gram56_rightRows.map Grid.ofRows
private theorem box27516_4_gram56_right_eq : splitChild? row27516Orientation.signs box27516_4_gram56_run32 0 0 5 9 (-82127033136313) true = box27516_4_gram56_right := by decide +kernel

private def box27516_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram56_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram57_run0 : Option (Grid 12) := box27516_4_gram57_run0Rows.map Grid.ofRows
private theorem box27516_4_gram57_run0_eq : (box27516_4_gram56_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram57_run0 := by decide +kernel

private theorem box27516_4_gram57_run : box27516_4_gram56_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram57_run0 :=
  box27516_4_gram57_run0_eq

def box27516_4_gram57 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram57_checked : box27516_4_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram57_run (by decide +kernel)

private def box27516_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram56_right.bind (run row27516Orientation.signs 12 0x65b382b1b26121606310321086b9b895b195859360212160))).map Grid.toRows)
private def box27516_4_gram58_run0 : Option (Grid 12) := box27516_4_gram58_run0Rows.map Grid.ofRows
private theorem box27516_4_gram58_run0_eq : (box27516_4_gram56_right.bind (run row27516Orientation.signs 12 0x65b382b1b26121606310321086b9b895b195859360212160)) = box27516_4_gram58_run0 := by decide +kernel

private theorem box27516_4_gram58_run : box27516_4_gram56_right.bind (run row27516Orientation.signs 12 0x65b382b1b26121606310321086b9b895b195859360212160) = box27516_4_gram58_run0 :=
  box27516_4_gram58_run0_eq

private def box27516_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram58_run0 0 0 1 9 (140215825631434) false).map Grid.toRows)
private def box27516_4_gram58_left : Option (Grid 12) := box27516_4_gram58_leftRows.map Grid.ofRows
private theorem box27516_4_gram58_left_eq : splitChild? row27516Orientation.signs box27516_4_gram58_run0 0 0 1 9 (140215825631434) false = box27516_4_gram58_left := by decide +kernel

private def box27516_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram58_run0 0 0 1 9 (140215825631434) true).map Grid.toRows)
private def box27516_4_gram58_right : Option (Grid 12) := box27516_4_gram58_rightRows.map Grid.ofRows
private theorem box27516_4_gram58_right_eq : splitChild? row27516Orientation.signs box27516_4_gram58_run0 0 0 1 9 (140215825631434) true = box27516_4_gram58_right := by decide +kernel

private def box27516_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram58_left.bind (run row27516Orientation.signs 32 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b2537062826152619641864185415341543180314031602187907590218097407640923082306120521075a86394609484938193809380438691549143915091874190317190))).map Grid.toRows)
private def box27516_4_gram59_run0 : Option (Grid 12) := box27516_4_gram59_run0Rows.map Grid.ofRows
private theorem box27516_4_gram59_run0_eq : (box27516_4_gram58_left.bind (run row27516Orientation.signs 32 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b2537062826152619641864185415341543180314031602187907590218097407640923082306120521075a86394609484938193809380438691549143915091874190317190)) = box27516_4_gram59_run0 := by decide +kernel

private def box27516_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram59_run0.bind (run row27516Orientation.signs 32 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b25370628261))).map Grid.toRows)
private def box27516_4_gram59_run32 : Option (Grid 12) := box27516_4_gram59_run32Rows.map Grid.ofRows
private theorem box27516_4_gram59_run32_eq : (box27516_4_gram59_run0.bind (run row27516Orientation.signs 32 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b25370628261)) = box27516_4_gram59_run32 := by decide +kernel

private def box27516_4_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram59_run32.bind (run row27516Orientation.signs 6 0x7064765476b375b365b354b3))).map Grid.toRows)
private def box27516_4_gram59_run64 : Option (Grid 12) := box27516_4_gram59_run64Rows.map Grid.ofRows
private theorem box27516_4_gram59_run64_eq : (box27516_4_gram59_run32.bind (run row27516Orientation.signs 6 0x7064765476b375b365b354b3)) = box27516_4_gram59_run64 := by decide +kernel

private theorem box27516_4_gram59_run : box27516_4_gram58_left.bind (run row27516Orientation.signs 70 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b2537062826152619641864185415341543180314031602187907590218097407640923082306120521075a86394609484938193809380438691549143915091874190317190) = box27516_4_gram59_run64 :=
  run_from_eq row27516Orientation.signs 32 38 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b2537062826152619641864185415341543180314031602187907590218097407640923082306120521075a86394609484938193809380438691549143915091874190317190 box27516_4_gram59_run0_eq (run_from_eq row27516Orientation.signs 32 6 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b25370628261 box27516_4_gram59_run32_eq (box27516_4_gram59_run64_eq))

def box27516_4_gram59 : Tree 12 := .close 70 0x7064765476b375b365b354b3b463b75353b2b7927092b7626391b361b2619261526196319231632160213280218097407340823061206310321075a885a792b687a560948593b2537062826152619641864185415341543180314031602187907590218097407640923082306120521075a86394609484938193809380438691549143915091874190317190
private theorem box27516_4_gram59_checked : box27516_4_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram58_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram59_run (by decide +kernel)

private def box27516_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram58_right.bind (run row27516Orientation.signs 14 0x603263b132b1b2616021218082306120b19560948193809396b19031))).map Grid.toRows)
private def box27516_4_gram60_run0 : Option (Grid 12) := box27516_4_gram60_run0Rows.map Grid.ofRows
private theorem box27516_4_gram60_run0_eq : (box27516_4_gram58_right.bind (run row27516Orientation.signs 14 0x603263b132b1b2616021218082306120b19560948193809396b19031)) = box27516_4_gram60_run0 := by decide +kernel

private theorem box27516_4_gram60_run : box27516_4_gram58_right.bind (run row27516Orientation.signs 14 0x603263b132b1b2616021218082306120b19560948193809396b19031) = box27516_4_gram60_run0 :=
  box27516_4_gram60_run0_eq

def box27516_4_gram60 : Tree 12 := .close 14 0x603263b132b1b2616021218082306120b19560948193809396b19031
private theorem box27516_4_gram60_checked : box27516_4_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram60_run (by decide +kernel)

def box27516_4_gram58 : Tree 12 := .split 12 0x65b382b1b26121606310321086b9b895b195859360212160 1 9 (140215825631434) box27516_4_gram59 box27516_4_gram60
private theorem box27516_4_gram58_checked : box27516_4_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram58_run box27516_4_gram58_left_eq box27516_4_gram58_right_eq box27516_4_gram59_checked box27516_4_gram60_checked

def box27516_4_gram56 : Tree 12 := .split 34 0x602187902160974082a770627341602187902160974076406120609470624031602121607640612063946094438180314031602121607194619460948193804343919031 5 9 (-82127033136313) box27516_4_gram57 box27516_4_gram58
private theorem box27516_4_gram56_checked : box27516_4_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram56_run box27516_4_gram56_left_eq box27516_4_gram56_right_eq box27516_4_gram57_checked box27516_4_gram58_checked

private def box27516_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram55_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram61_run0 : Option (Grid 12) := box27516_4_gram61_run0Rows.map Grid.ofRows
private theorem box27516_4_gram61_run0_eq : (box27516_4_gram55_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram61_run0 := by decide +kernel

private theorem box27516_4_gram61_run : box27516_4_gram55_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram61_run0 :=
  box27516_4_gram61_run0_eq

def box27516_4_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram61_checked : box27516_4_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram61_run (by decide +kernel)

def box27516_4_gram55 : Tree 12 := .split 1 0x65b9 1 9 (153605889195070) box27516_4_gram56 box27516_4_gram61
private theorem box27516_4_gram55_checked : box27516_4_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram55_run box27516_4_gram55_left_eq box27516_4_gram55_right_eq box27516_4_gram56_checked box27516_4_gram61_checked

private theorem box27516_4_gram62_run : box27516_4_gram54_right.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram54_right :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram54_right

private def box27516_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram54_right 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27516_4_gram62_left : Option (Grid 12) := box27516_4_gram62_leftRows.map Grid.ofRows
private theorem box27516_4_gram62_left_eq : splitChild? row27516Orientation.signs box27516_4_gram54_right 0 0 1 9 (166230412370487) false = box27516_4_gram62_left := by decide +kernel

private def box27516_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram54_right 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27516_4_gram62_right : Option (Grid 12) := box27516_4_gram62_rightRows.map Grid.ofRows
private theorem box27516_4_gram62_right_eq : splitChild? row27516Orientation.signs box27516_4_gram54_right 0 0 1 9 (166230412370487) true = box27516_4_gram62_right := by decide +kernel

private def box27516_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram62_left.bind (run row27516Orientation.signs 17 0x8790739070626021216076406094403165b14381b198639481938043439180919031))).map Grid.toRows)
private def box27516_4_gram63_run0 : Option (Grid 12) := box27516_4_gram63_run0Rows.map Grid.ofRows
private theorem box27516_4_gram63_run0_eq : (box27516_4_gram62_left.bind (run row27516Orientation.signs 17 0x8790739070626021216076406094403165b14381b198639481938043439180919031)) = box27516_4_gram63_run0 := by decide +kernel

private theorem box27516_4_gram63_run : box27516_4_gram62_left.bind (run row27516Orientation.signs 17 0x8790739070626021216076406094403165b14381b198639481938043439180919031) = box27516_4_gram63_run0 :=
  box27516_4_gram63_run0_eq

private def box27516_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram63_run0 0 0 5 9 (-39312304330711) false).map Grid.toRows)
private def box27516_4_gram63_left : Option (Grid 12) := box27516_4_gram63_leftRows.map Grid.ofRows
private theorem box27516_4_gram63_left_eq : splitChild? row27516Orientation.signs box27516_4_gram63_run0 0 0 5 9 (-39312304330711) false = box27516_4_gram63_left := by decide +kernel

private def box27516_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram63_run0 0 0 5 9 (-39312304330711) true).map Grid.toRows)
private def box27516_4_gram63_right : Option (Grid 12) := box27516_4_gram63_rightRows.map Grid.ofRows
private theorem box27516_4_gram63_right_eq : splitChild? row27516Orientation.signs box27516_4_gram63_run0 0 0 5 9 (-39312304330711) true = box27516_4_gram63_right := by decide +kernel

private def box27516_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram63_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_4_gram64_run0 : Option (Grid 12) := box27516_4_gram64_run0Rows.map Grid.ofRows
private theorem box27516_4_gram64_run0_eq : (box27516_4_gram63_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_4_gram64_run0 := by decide +kernel

private theorem box27516_4_gram64_run : box27516_4_gram63_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_4_gram64_run0 :=
  box27516_4_gram64_run0_eq

private def box27516_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram64_run0 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27516_4_gram64_left : Option (Grid 12) := box27516_4_gram64_leftRows.map Grid.ofRows
private theorem box27516_4_gram64_left_eq : splitChild? row27516Orientation.signs box27516_4_gram64_run0 0 0 1 9 (146528087219142) false = box27516_4_gram64_left := by decide +kernel

private def box27516_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram64_run0 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27516_4_gram64_right : Option (Grid 12) := box27516_4_gram64_rightRows.map Grid.ofRows
private theorem box27516_4_gram64_right_eq : splitChild? row27516Orientation.signs box27516_4_gram64_run0 0 0 1 9 (146528087219142) true = box27516_4_gram64_right := by decide +kernel

private def box27516_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram64_left.bind (run row27516Orientation.signs 27 0x87a587907590974075a885a787a5706260218790759021609740764075a8609480437062803140318790764060948193439180919031))).map Grid.toRows)
private def box27516_4_gram65_run0 : Option (Grid 12) := box27516_4_gram65_run0Rows.map Grid.ofRows
private theorem box27516_4_gram65_run0_eq : (box27516_4_gram64_left.bind (run row27516Orientation.signs 27 0x87a587907590974075a885a787a5706260218790759021609740764075a8609480437062803140318790764060948193439180919031)) = box27516_4_gram65_run0 := by decide +kernel

private theorem box27516_4_gram65_run : box27516_4_gram64_left.bind (run row27516Orientation.signs 27 0x87a587907590974075a885a787a5706260218790759021609740764075a8609480437062803140318790764060948193439180919031) = box27516_4_gram65_run0 :=
  box27516_4_gram65_run0_eq

def box27516_4_gram65 : Tree 12 := .close 27 0x87a587907590974075a885a787a5706260218790759021609740764075a8609480437062803140318790764060948193439180919031
private theorem box27516_4_gram65_checked : box27516_4_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram64_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram65_run (by decide +kernel)

private def box27516_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031))).map Grid.toRows)
private def box27516_4_gram66_run0 : Option (Grid 12) := box27516_4_gram66_run0Rows.map Grid.ofRows
private theorem box27516_4_gram66_run0_eq : (box27516_4_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031)) = box27516_4_gram66_run0 := by decide +kernel

private theorem box27516_4_gram66_run : box27516_4_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031) = box27516_4_gram66_run0 :=
  box27516_4_gram66_run0_eq

def box27516_4_gram66 : Tree 12 := .close 7 0x6120609440818031819396b19031
private theorem box27516_4_gram66_checked : box27516_4_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram66_run (by decide +kernel)

def box27516_4_gram64 : Tree 12 := .split 1 0x8593 1 9 (146528087219142) box27516_4_gram65 box27516_4_gram66
private theorem box27516_4_gram64_checked : box27516_4_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram64_run box27516_4_gram64_left_eq box27516_4_gram64_right_eq box27516_4_gram65_checked box27516_4_gram66_checked

private def box27516_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram63_right.bind (run row27516Orientation.signs 32 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395a095a983a398a395a983a398a395a983a398a395a983a398a395a983a0835031a3985097a395a98375a8a398b395a395a985859385b953b96021759021603210))).map Grid.toRows)
private def box27516_4_gram67_run0 : Option (Grid 12) := box27516_4_gram67_run0Rows.map Grid.ofRows
private theorem box27516_4_gram67_run0_eq : (box27516_4_gram63_right.bind (run row27516Orientation.signs 32 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395a095a983a398a395a983a398a395a983a398a395a983a398a395a983a0835031a3985097a395a98375a8a398b395a395a985859385b953b96021759021603210)) = box27516_4_gram67_run0 := by decide +kernel

private def box27516_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram67_run0.bind (run row27516Orientation.signs 30 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395))).map Grid.toRows)
private def box27516_4_gram67_run32 : Option (Grid 12) := box27516_4_gram67_run32Rows.map Grid.ofRows
private theorem box27516_4_gram67_run32_eq : (box27516_4_gram67_run0.bind (run row27516Orientation.signs 30 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395)) = box27516_4_gram67_run32 := by decide +kernel

private theorem box27516_4_gram67_run : box27516_4_gram63_right.bind (run row27516Orientation.signs 62 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395a095a983a398a395a983a398a395a983a398a395a983a398a395a983a0835031a3985097a395a98375a8a398b395a395a985859385b953b96021759021603210) = box27516_4_gram67_run32 :=
  run_from_eq row27516Orientation.signs 32 30 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395a095a983a398a395a983a398a395a983a398a395a983a398a395a983a0835031a3985097a395a98375a8a398b395a395a985859385b953b96021759021603210 box27516_4_gram67_run0_eq (box27516_4_gram67_run32_eq)

private def box27516_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram67_run32 0 0 1 9 (146528087219142) false).map Grid.toRows)
private def box27516_4_gram67_left : Option (Grid 12) := box27516_4_gram67_leftRows.map Grid.ofRows
private theorem box27516_4_gram67_left_eq : splitChild? row27516Orientation.signs box27516_4_gram67_run32 0 0 1 9 (146528087219142) false = box27516_4_gram67_left := by decide +kernel

private def box27516_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram67_run32 0 0 1 9 (146528087219142) true).map Grid.toRows)
private def box27516_4_gram67_right : Option (Grid 12) := box27516_4_gram67_rightRows.map Grid.ofRows
private theorem box27516_4_gram67_right_eq : splitChild? row27516Orientation.signs box27516_4_gram67_run32 0 0 1 9 (146528087219142) true = box27516_4_gram67_right := by decide +kernel

private def box27516_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram67_left.bind (run row27516Orientation.signs 16 0xa674a6b376b3b7a3a493ba53a953637263915391439173a0a970a47076407620))).map Grid.toRows)
private def box27516_4_gram68_run0 : Option (Grid 12) := box27516_4_gram68_run0Rows.map Grid.ofRows
private theorem box27516_4_gram68_run0_eq : (box27516_4_gram67_left.bind (run row27516Orientation.signs 16 0xa674a6b376b3b7a3a493ba53a953637263915391439173a0a970a47076407620)) = box27516_4_gram68_run0 := by decide +kernel

private theorem box27516_4_gram68_run : box27516_4_gram67_left.bind (run row27516Orientation.signs 16 0xa674a6b376b3b7a3a493ba53a953637263915391439173a0a970a47076407620) = box27516_4_gram68_run0 :=
  box27516_4_gram68_run0_eq

def box27516_4_gram68 : Tree 12 := .close 16 0xa674a6b376b3b7a3a493ba53a953637263915391439173a0a970a47076407620
private theorem box27516_4_gram68_checked : box27516_4_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram68_run (by decide +kernel)

private def box27516_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram67_right.bind (run row27516Orientation.signs 18 0xa1656194a674a6b376b365b3b7a3a493a193ba53a953637296b173a0a970a47076407620))).map Grid.toRows)
private def box27516_4_gram69_run0 : Option (Grid 12) := box27516_4_gram69_run0Rows.map Grid.ofRows
private theorem box27516_4_gram69_run0_eq : (box27516_4_gram67_right.bind (run row27516Orientation.signs 18 0xa1656194a674a6b376b365b3b7a3a493a193ba53a953637296b173a0a970a47076407620)) = box27516_4_gram69_run0 := by decide +kernel

private theorem box27516_4_gram69_run : box27516_4_gram67_right.bind (run row27516Orientation.signs 18 0xa1656194a674a6b376b365b3b7a3a493a193ba53a953637296b173a0a970a47076407620) = box27516_4_gram69_run0 :=
  box27516_4_gram69_run0_eq

def box27516_4_gram69 : Tree 12 := .close 18 0xa1656194a674a6b376b365b3b7a3a493a193ba53a953637296b173a0a970a47076407620
private theorem box27516_4_gram69_checked : box27516_4_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram69_run (by decide +kernel)

def box27516_4_gram67 : Tree 12 := .split 62 0xa6b970a9a398a097ba95b795a3957395a095a983ba53a97075a9a398a395a095a983a970a398a395a095a983a970a398a395a095a983a970a398a395a095a983a398a395a983a398a395a983a398a395a983a398a395a983a0835031a3985097a395a98375a8a398b395a395a985859385b953b96021759021603210 1 9 (146528087219142) box27516_4_gram68 box27516_4_gram69
private theorem box27516_4_gram67_checked : box27516_4_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram67_run box27516_4_gram67_left_eq box27516_4_gram67_right_eq box27516_4_gram68_checked box27516_4_gram69_checked

def box27516_4_gram63 : Tree 12 := .split 17 0x8790739070626021216076406094403165b14381b198639481938043439180919031 5 9 (-39312304330711) box27516_4_gram64 box27516_4_gram67
private theorem box27516_4_gram63_checked : box27516_4_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram63_run box27516_4_gram63_left_eq box27516_4_gram63_right_eq box27516_4_gram64_checked box27516_4_gram67_checked

private def box27516_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram62_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391))).map Grid.toRows)
private def box27516_4_gram70_run0 : Option (Grid 12) := box27516_4_gram70_run0Rows.map Grid.ofRows
private theorem box27516_4_gram70_run0_eq : (box27516_4_gram62_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391)) = box27516_4_gram70_run0 := by decide +kernel

private theorem box27516_4_gram70_run : box27516_4_gram62_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391) = box27516_4_gram70_run0 :=
  box27516_4_gram70_run0_eq

def box27516_4_gram70 : Tree 12 := .close 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391
private theorem box27516_4_gram70_checked : box27516_4_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram70_run (by decide +kernel)

def box27516_4_gram62 : Tree 12 := .split 0 0x0 1 9 (166230412370487) box27516_4_gram63 box27516_4_gram70
private theorem box27516_4_gram62_checked : box27516_4_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram62_run box27516_4_gram62_left_eq box27516_4_gram62_right_eq box27516_4_gram63_checked box27516_4_gram70_checked

def box27516_4_gram54 : Tree 12 := .split 1 0x96b1 5 9 (-60719668733512) box27516_4_gram55 box27516_4_gram62
theorem box27516_4_gram54_checked : box27516_4_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram54_run box27516_4_gram54_left_eq box27516_4_gram54_right_eq box27516_4_gram55_checked box27516_4_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
