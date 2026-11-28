module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram54_left.bind (run row27658Orientation.signs 5 0xb3844350502154718071))).map Grid.toRows)
private def box27658_10_gram55_run0 : Option (Grid 12) := box27658_10_gram55_run0Rows.map Grid.ofRows
private theorem box27658_10_gram55_run0_eq : (box27658_10_gram54_left.bind (run row27658Orientation.signs 5 0xb3844350502154718071)) = box27658_10_gram55_run0 := by decide +kernel

private theorem box27658_10_gram55_run : box27658_10_gram54_left.bind (run row27658Orientation.signs 5 0xb3844350502154718071) = box27658_10_gram55_run0 :=
  box27658_10_gram55_run0_eq

private def box27658_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram55_run0 0 0 0 7 (80104302276107) false).map Grid.toRows)
private def box27658_10_gram55_left : Option (Grid 12) := box27658_10_gram55_leftRows.map Grid.ofRows
private theorem box27658_10_gram55_left_eq : splitChild? row27658Orientation.signs box27658_10_gram55_run0 0 0 0 7 (80104302276107) false = box27658_10_gram55_left := by decide +kernel

private def box27658_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram55_run0 0 0 0 7 (80104302276107) true).map Grid.toRows)
private def box27658_10_gram55_right : Option (Grid 12) := box27658_10_gram55_rightRows.map Grid.ofRows
private theorem box27658_10_gram55_right_eq : splitChild? row27658Orientation.signs box27658_10_gram55_run0 0 0 0 7 (80104302276107) true = box27658_10_gram55_right := by decide +kernel

private def box27658_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram55_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310))).map Grid.toRows)
private def box27658_10_gram56_run0 : Option (Grid 12) := box27658_10_gram56_run0Rows.map Grid.ofRows
private theorem box27658_10_gram56_run0_eq : (box27658_10_gram55_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310)) = box27658_10_gram56_run0 := by decide +kernel

private theorem box27658_10_gram56_run : box27658_10_gram55_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310) = box27658_10_gram56_run0 :=
  box27658_10_gram56_run0_eq

private def box27658_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram56_run0 0 0 1 7 (-109305216437153) false).map Grid.toRows)
private def box27658_10_gram56_left : Option (Grid 12) := box27658_10_gram56_leftRows.map Grid.ofRows
private theorem box27658_10_gram56_left_eq : splitChild? row27658Orientation.signs box27658_10_gram56_run0 0 0 1 7 (-109305216437153) false = box27658_10_gram56_left := by decide +kernel

private def box27658_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram56_run0 0 0 1 7 (-109305216437153) true).map Grid.toRows)
private def box27658_10_gram56_right : Option (Grid 12) := box27658_10_gram56_rightRows.map Grid.ofRows
private theorem box27658_10_gram56_right_eq : splitChild? row27658Orientation.signs box27658_10_gram56_run0 0 0 1 7 (-109305216437153) true = box27658_10_gram56_right := by decide +kernel

private def box27658_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram56_left.bind (run row27658Orientation.signs 23 0xb1849174b193905391529270974095409140b0849053405153419540b38454714371527180715071437021707310))).map Grid.toRows)
private def box27658_10_gram57_run0 : Option (Grid 12) := box27658_10_gram57_run0Rows.map Grid.ofRows
private theorem box27658_10_gram57_run0_eq : (box27658_10_gram56_left.bind (run row27658Orientation.signs 23 0xb1849174b193905391529270974095409140b0849053405153419540b38454714371527180715071437021707310)) = box27658_10_gram57_run0 := by decide +kernel

private theorem box27658_10_gram57_run : box27658_10_gram56_left.bind (run row27658Orientation.signs 23 0xb1849174b193905391529270974095409140b0849053405153419540b38454714371527180715071437021707310) = box27658_10_gram57_run0 :=
  box27658_10_gram57_run0_eq

private def box27658_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram57_run0 0 0 0 7 (74534443934921) false).map Grid.toRows)
private def box27658_10_gram57_left : Option (Grid 12) := box27658_10_gram57_leftRows.map Grid.ofRows
private theorem box27658_10_gram57_left_eq : splitChild? row27658Orientation.signs box27658_10_gram57_run0 0 0 0 7 (74534443934921) false = box27658_10_gram57_left := by decide +kernel

private def box27658_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram57_run0 0 0 0 7 (74534443934921) true).map Grid.toRows)
private def box27658_10_gram57_right : Option (Grid 12) := box27658_10_gram57_rightRows.map Grid.ofRows
private theorem box27658_10_gram57_right_eq : splitChild? row27658Orientation.signs box27658_10_gram57_run0 0 0 0 7 (74534443934921) true = box27658_10_gram57_right := by decide +kernel

private def box27658_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram57_left.bind (run row27658Orientation.signs 32 0x965395626352653292709740954065bab59390735341b62143709740b296b284b1844051b621847092708270907380736132b281827152714271507140714251b2909270327021707310))).map Grid.toRows)
private def box27658_10_gram58_run0 : Option (Grid 12) := box27658_10_gram58_run0Rows.map Grid.ofRows
private theorem box27658_10_gram58_run0_eq : (box27658_10_gram57_left.bind (run row27658Orientation.signs 32 0x965395626352653292709740954065bab59390735341b62143709740b296b284b1844051b621847092708270907380736132b281827152714271507140714251b2909270327021707310)) = box27658_10_gram58_run0 := by decide +kernel

private def box27658_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram58_run0.bind (run row27658Orientation.signs 5 0x96539562635265329270))).map Grid.toRows)
private def box27658_10_gram58_run32 : Option (Grid 12) := box27658_10_gram58_run32Rows.map Grid.ofRows
private theorem box27658_10_gram58_run32_eq : (box27658_10_gram58_run0.bind (run row27658Orientation.signs 5 0x96539562635265329270)) = box27658_10_gram58_run32 := by decide +kernel

private theorem box27658_10_gram58_run : box27658_10_gram57_left.bind (run row27658Orientation.signs 37 0x965395626352653292709740954065bab59390735341b62143709740b296b284b1844051b621847092708270907380736132b281827152714271507140714251b2909270327021707310) = box27658_10_gram58_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x965395626352653292709740954065bab59390735341b62143709740b296b284b1844051b621847092708270907380736132b281827152714271507140714251b2909270327021707310 box27658_10_gram58_run0_eq (box27658_10_gram58_run32_eq)

def box27658_10_gram58 : Tree 12 := .close 37 0x965395626352653292709740954065bab59390735341b62143709740b296b284b1844051b621847092708270907380736132b281827152714271507140714251b2909270327021707310
private theorem box27658_10_gram58_checked : box27658_10_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram58_run (by decide +kernel)

private def box27658_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram57_right.bind (run row27658Orientation.signs 32 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b193917390536532b281534197409540b3849174b1939173907361324371827152715071b29092703270217097407310))).map Grid.toRows)
private def box27658_10_gram59_run0 : Option (Grid 12) := box27658_10_gram59_run0Rows.map Grid.ofRows
private theorem box27658_10_gram59_run0_eq : (box27658_10_gram57_right.bind (run row27658Orientation.signs 32 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b193917390536532b281534197409540b3849174b1939173907361324371827152715071b29092703270217097407310)) = box27658_10_gram59_run0 := by decide +kernel

private def box27658_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram59_run0.bind (run row27658Orientation.signs 26 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053))).map Grid.toRows)
private def box27658_10_gram59_run32 : Option (Grid 12) := box27658_10_gram59_run32Rows.map Grid.ofRows
private theorem box27658_10_gram59_run32_eq : (box27658_10_gram59_run0.bind (run row27658Orientation.signs 26 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053)) = box27658_10_gram59_run32 := by decide +kernel

private theorem box27658_10_gram59_run : box27658_10_gram57_right.bind (run row27658Orientation.signs 58 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b193917390536532b281534197409540b3849174b1939173907361324371827152715071b29092703270217097407310) = box27658_10_gram59_run32 :=
  run_from_eq row27658Orientation.signs 32 26 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b193917390536532b281534197409540b3849174b1939173907361324371827152715071b29092703270217097407310 box27658_10_gram59_run0_eq (box27658_10_gram59_run32_eq)

def box27658_10_gram59 : Tree 12 := .close 58 0x659395639562635265bab593b352b261b621b6a5b593b1936152954065bab296b6a5b62165bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b193917390536532b281534197409540b3849174b1939173907361324371827152715071b29092703270217097407310
private theorem box27658_10_gram59_checked : box27658_10_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram59_run (by decide +kernel)

def box27658_10_gram57 : Tree 12 := .split 23 0xb1849174b193905391529270974095409140b0849053405153419540b38454714371527180715071437021707310 0 7 (74534443934921) box27658_10_gram58 box27658_10_gram59
private theorem box27658_10_gram57_checked : box27658_10_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram57_run box27658_10_gram57_left_eq box27658_10_gram57_right_eq box27658_10_gram58_checked box27658_10_gram59_checked

private def box27658_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram56_right.bind (run row27658Orientation.signs 32 0xb2969174b62192709053b281b184b193915284709270974095409140b3849053613240515341827043509540b2403210b08480736152547143718271527142715071407142515021327021707310))).map Grid.toRows)
private def box27658_10_gram60_run0 : Option (Grid 12) := box27658_10_gram60_run0Rows.map Grid.ofRows
private theorem box27658_10_gram60_run0_eq : (box27658_10_gram56_right.bind (run row27658Orientation.signs 32 0xb2969174b62192709053b281b184b193915284709270974095409140b3849053613240515341827043509540b2403210b08480736152547143718271527142715071407142515021327021707310)) = box27658_10_gram60_run0 := by decide +kernel

private def box27658_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram60_run0.bind (run row27658Orientation.signs 7 0xb2969174b62192709053b281b184))).map Grid.toRows)
private def box27658_10_gram60_run32 : Option (Grid 12) := box27658_10_gram60_run32Rows.map Grid.ofRows
private theorem box27658_10_gram60_run32_eq : (box27658_10_gram60_run0.bind (run row27658Orientation.signs 7 0xb2969174b62192709053b281b184)) = box27658_10_gram60_run32 := by decide +kernel

private theorem box27658_10_gram60_run : box27658_10_gram56_right.bind (run row27658Orientation.signs 39 0xb2969174b62192709053b281b184b193915284709270974095409140b3849053613240515341827043509540b2403210b08480736152547143718271527142715071407142515021327021707310) = box27658_10_gram60_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb2969174b62192709053b281b184b193915284709270974095409140b3849053613240515341827043509540b2403210b08480736152547143718271527142715071407142515021327021707310 box27658_10_gram60_run0_eq (box27658_10_gram60_run32_eq)

private def box27658_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram60_run32 0 0 0 7 (74534443934921) false).map Grid.toRows)
private def box27658_10_gram60_left : Option (Grid 12) := box27658_10_gram60_leftRows.map Grid.ofRows
private theorem box27658_10_gram60_left_eq : splitChild? row27658Orientation.signs box27658_10_gram60_run32 0 0 0 7 (74534443934921) false = box27658_10_gram60_left := by decide +kernel

private def box27658_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram60_run32 0 0 0 7 (74534443934921) true).map Grid.toRows)
private def box27658_10_gram60_right : Option (Grid 12) := box27658_10_gram60_rightRows.map Grid.ofRows
private theorem box27658_10_gram60_right_eq : splitChild? row27658Orientation.signs box27658_10_gram60_run32 0 0 0 7 (74534443934921) true = box27658_10_gram60_right := by decide +kernel

private def box27658_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram60_left.bind (run row27658Orientation.signs 28 0x9563635253414370954065ba90534051b621b54095403210b284b184b0848193987382738073613252715071502198708470327021707310))).map Grid.toRows)
private def box27658_10_gram61_run0 : Option (Grid 12) := box27658_10_gram61_run0Rows.map Grid.ofRows
private theorem box27658_10_gram61_run0_eq : (box27658_10_gram60_left.bind (run row27658Orientation.signs 28 0x9563635253414370954065ba90534051b621b54095403210b284b184b0848193987382738073613252715071502198708470327021707310)) = box27658_10_gram61_run0 := by decide +kernel

private theorem box27658_10_gram61_run : box27658_10_gram60_left.bind (run row27658Orientation.signs 28 0x9563635253414370954065ba90534051b621b54095403210b284b184b0848193987382738073613252715071502198708470327021707310) = box27658_10_gram61_run0 :=
  box27658_10_gram61_run0_eq

def box27658_10_gram61 : Tree 12 := .close 28 0x9563635253414370954065ba90534051b621b54095403210b284b184b0848193987382738073613252715071502198708470327021707310
private theorem box27658_10_gram61_checked : box27658_10_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram61_run (by decide +kernel)

private def box27658_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram60_right.bind (run row27658Orientation.signs 32 0x9653956263526532954065bab593925390535341b6219540b296b284b18481939873827392539053613243715271507142515341b621987084704370427032702170974095407310))).map Grid.toRows)
private def box27658_10_gram62_run0 : Option (Grid 12) := box27658_10_gram62_run0Rows.map Grid.ofRows
private theorem box27658_10_gram62_run0_eq : (box27658_10_gram60_right.bind (run row27658Orientation.signs 32 0x9653956263526532954065bab593925390535341b6219540b296b284b18481939873827392539053613243715271507142515341b621987084704370427032702170974095407310)) = box27658_10_gram62_run0 := by decide +kernel

private def box27658_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram62_run0.bind (run row27658Orientation.signs 4 0x9653956263526532))).map Grid.toRows)
private def box27658_10_gram62_run32 : Option (Grid 12) := box27658_10_gram62_run32Rows.map Grid.ofRows
private theorem box27658_10_gram62_run32_eq : (box27658_10_gram62_run0.bind (run row27658Orientation.signs 4 0x9653956263526532)) = box27658_10_gram62_run32 := by decide +kernel

private theorem box27658_10_gram62_run : box27658_10_gram60_right.bind (run row27658Orientation.signs 36 0x9653956263526532954065bab593925390535341b6219540b296b284b18481939873827392539053613243715271507142515341b621987084704370427032702170974095407310) = box27658_10_gram62_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x9653956263526532954065bab593925390535341b6219540b296b284b18481939873827392539053613243715271507142515341b621987084704370427032702170974095407310 box27658_10_gram62_run0_eq (box27658_10_gram62_run32_eq)

def box27658_10_gram62 : Tree 12 := .close 36 0x9653956263526532954065bab593925390535341b6219540b296b284b18481939873827392539053613243715271507142515341b621987084704370427032702170974095407310
private theorem box27658_10_gram62_checked : box27658_10_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram62_run (by decide +kernel)

def box27658_10_gram60 : Tree 12 := .split 39 0xb2969174b62192709053b281b184b193915284709270974095409140b3849053613240515341827043509540b2403210b08480736152547143718271527142715071407142515021327021707310 0 7 (74534443934921) box27658_10_gram61 box27658_10_gram62
private theorem box27658_10_gram60_checked : box27658_10_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram60_run box27658_10_gram60_left_eq box27658_10_gram60_right_eq box27658_10_gram61_checked box27658_10_gram62_checked

def box27658_10_gram56 : Tree 12 := .split 7 0x21305074b0838073407132707310 1 7 (-109305216437153) box27658_10_gram57 box27658_10_gram60
private theorem box27658_10_gram56_checked : box27658_10_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram56_run box27658_10_gram56_left_eq box27658_10_gram56_right_eq box27658_10_gram57_checked box27658_10_gram60_checked

private def box27658_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram55_right.bind (run row27658Orientation.signs 6 0x213080738071437032707310))).map Grid.toRows)
private def box27658_10_gram63_run0 : Option (Grid 12) := box27658_10_gram63_run0Rows.map Grid.ofRows
private theorem box27658_10_gram63_run0_eq : (box27658_10_gram55_right.bind (run row27658Orientation.signs 6 0x213080738071437032707310)) = box27658_10_gram63_run0 := by decide +kernel

private theorem box27658_10_gram63_run : box27658_10_gram55_right.bind (run row27658Orientation.signs 6 0x213080738071437032707310) = box27658_10_gram63_run0 :=
  box27658_10_gram63_run0_eq

private def box27658_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram63_run0 0 0 1 7 (-109305216437153) false).map Grid.toRows)
private def box27658_10_gram63_left : Option (Grid 12) := box27658_10_gram63_leftRows.map Grid.ofRows
private theorem box27658_10_gram63_left_eq : splitChild? row27658Orientation.signs box27658_10_gram63_run0 0 0 1 7 (-109305216437153) false = box27658_10_gram63_left := by decide +kernel

private def box27658_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram63_run0 0 0 1 7 (-109305216437153) true).map Grid.toRows)
private def box27658_10_gram63_right : Option (Grid 12) := box27658_10_gram63_rightRows.map Grid.ofRows
private theorem box27658_10_gram63_right_eq : splitChild? row27658Orientation.signs box27658_10_gram63_run0 0 0 1 7 (-109305216437153) true = box27658_10_gram63_right := by decide +kernel

private def box27658_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram63_left.bind (run row27658Orientation.signs 24 0x65ba9174b593954090539740954090539540b08350734051534150414031b38461727632547143718271507132707310))).map Grid.toRows)
private def box27658_10_gram64_run0 : Option (Grid 12) := box27658_10_gram64_run0Rows.map Grid.ofRows
private theorem box27658_10_gram64_run0_eq : (box27658_10_gram63_left.bind (run row27658Orientation.signs 24 0x65ba9174b593954090539740954090539540b08350734051534150414031b38461727632547143718271507132707310)) = box27658_10_gram64_run0 := by decide +kernel

private theorem box27658_10_gram64_run : box27658_10_gram63_left.bind (run row27658Orientation.signs 24 0x65ba9174b593954090539740954090539540b08350734051534150414031b38461727632547143718271507132707310) = box27658_10_gram64_run0 :=
  box27658_10_gram64_run0_eq

private def box27658_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram64_run0 0 0 0 7 (85674160617293) false).map Grid.toRows)
private def box27658_10_gram64_left : Option (Grid 12) := box27658_10_gram64_leftRows.map Grid.ofRows
private theorem box27658_10_gram64_left_eq : splitChild? row27658Orientation.signs box27658_10_gram64_run0 0 0 0 7 (85674160617293) false = box27658_10_gram64_left := by decide +kernel

private def box27658_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram64_run0 0 0 0 7 (85674160617293) true).map Grid.toRows)
private def box27658_10_gram64_right : Option (Grid 12) := box27658_10_gram64_rightRows.map Grid.ofRows
private theorem box27658_10_gram64_right_eq : splitChild? row27658Orientation.signs box27658_10_gram64_run0 0 0 0 7 (85674160617293) true = box27658_10_gram64_right := by decide +kernel

private def box27658_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram64_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174b593b1935273917390536532b2814051534140312170974095402130b3849174b1938273527391736173807390537632613243715071b2909270327097407310))).map Grid.toRows)
private def box27658_10_gram65_run0 : Option (Grid 12) := box27658_10_gram65_run0Rows.map Grid.ofRows
private theorem box27658_10_gram65_run0_eq : (box27658_10_gram64_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174b593b1935273917390536532b2814051534140312170974095402130b3849174b1938273527391736173807390537632613243715071b2909270327097407310)) = box27658_10_gram65_run0 := by decide +kernel

private def box27658_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram65_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174))).map Grid.toRows)
private def box27658_10_gram65_run32 : Option (Grid 12) := box27658_10_gram65_run32Rows.map Grid.ofRows
private theorem box27658_10_gram65_run32_eq : (box27658_10_gram65_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174)) = box27658_10_gram65_run32 := by decide +kernel

private def box27658_10_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram65_run32.bind (run row27658Orientation.signs 31 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5))).map Grid.toRows)
private def box27658_10_gram65_run64 : Option (Grid 12) := box27658_10_gram65_run64Rows.map Grid.ofRows
private theorem box27658_10_gram65_run64_eq : (box27658_10_gram65_run32.bind (run row27658Orientation.signs 31 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5)) = box27658_10_gram65_run64 := by decide +kernel

private theorem box27658_10_gram65_run : box27658_10_gram64_left.bind (run row27658Orientation.signs 95 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174b593b1935273917390536532b2814051534140312170974095402130b3849174b1938273527391736173807390537632613243715071b2909270327097407310) = box27658_10_gram65_run64 :=
  run_from_eq row27658Orientation.signs 32 63 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174b593b1935273917390536532b2814051534140312170974095402130b3849174b1938273527391736173807390537632613243715071b2909270327097407310 box27658_10_gram65_run0_eq (run_from_eq row27658Orientation.signs 32 31 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174 box27658_10_gram65_run32_eq (box27658_10_gram65_run64_eq))

def box27658_10_gram65 : Tree 12 := .close 95 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b9b1a76397a796a296b7a5a975a175a763a7537653b352a3527632a3219270b74065baa3b96397a9b6b6a5b2a5a265b593b193b0839053b35276326532b261a351b6219740954065ba6397b296b6a5a1659174b593b193917390536532b281b6219740954065bab296b6a59174b593b1935273917390536532b2814051534140312170974095402130b3849174b1938273527391736173807390537632613243715071b2909270327097407310
private theorem box27658_10_gram65_checked : box27658_10_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram65_run (by decide +kernel)

private def box27658_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram64_right.bind (run row27658Orientation.signs 32 0xa296a97676a5a965926565a365735273a763a953a753a2539253a952a35276325341a321927097409540a3b96397a9b6b6a5a265a165b384b593657352736173507390537632437150714071534140314370327097407310))).map Grid.toRows)
private def box27658_10_gram66_run0 : Option (Grid 12) := box27658_10_gram66_run0Rows.map Grid.ofRows
private theorem box27658_10_gram66_run0_eq : (box27658_10_gram64_right.bind (run row27658Orientation.signs 32 0xa296a97676a5a965926565a365735273a763a953a753a2539253a952a35276325341a321927097409540a3b96397a9b6b6a5a265a165b384b593657352736173507390537632437150714071534140314370327097407310)) = box27658_10_gram66_run0 := by decide +kernel

private def box27658_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram66_run0.bind (run row27658Orientation.signs 12 0xa296a97676a5a965926565a365735273a763a953a753a253))).map Grid.toRows)
private def box27658_10_gram66_run32 : Option (Grid 12) := box27658_10_gram66_run32Rows.map Grid.ofRows
private theorem box27658_10_gram66_run32_eq : (box27658_10_gram66_run0.bind (run row27658Orientation.signs 12 0xa296a97676a5a965926565a365735273a763a953a753a253)) = box27658_10_gram66_run32 := by decide +kernel

private theorem box27658_10_gram66_run : box27658_10_gram64_right.bind (run row27658Orientation.signs 44 0xa296a97676a5a965926565a365735273a763a953a753a2539253a952a35276325341a321927097409540a3b96397a9b6b6a5a265a165b384b593657352736173507390537632437150714071534140314370327097407310) = box27658_10_gram66_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xa296a97676a5a965926565a365735273a763a953a753a2539253a952a35276325341a321927097409540a3b96397a9b6b6a5a265a165b384b593657352736173507390537632437150714071534140314370327097407310 box27658_10_gram66_run0_eq (box27658_10_gram66_run32_eq)

def box27658_10_gram66 : Tree 12 := .close 44 0xa296a97676a5a965926565a365735273a763a953a753a2539253a952a35276325341a321927097409540a3b96397a9b6b6a5a265a165b384b593657352736173507390537632437150714071534140314370327097407310
private theorem box27658_10_gram66_checked : box27658_10_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram66_run (by decide +kernel)

def box27658_10_gram64 : Tree 12 := .split 24 0x65ba9174b593954090539740954090539540b08350734051534150414031b38461727632547143718271507132707310 0 7 (85674160617293) box27658_10_gram65 box27658_10_gram66
private theorem box27658_10_gram64_checked : box27658_10_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram64_run box27658_10_gram64_left_eq box27658_10_gram64_right_eq box27658_10_gram65_checked box27658_10_gram66_checked

private def box27658_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram63_right.bind (run row27658Orientation.signs 21 0x90539540b184b19390539175917497409540b08350739053534140319540b38484715471437150714071))).map Grid.toRows)
private def box27658_10_gram67_run0 : Option (Grid 12) := box27658_10_gram67_run0Rows.map Grid.ofRows
private theorem box27658_10_gram67_run0_eq : (box27658_10_gram63_right.bind (run row27658Orientation.signs 21 0x90539540b184b19390539175917497409540b08350739053534140319540b38484715471437150714071)) = box27658_10_gram67_run0 := by decide +kernel

private theorem box27658_10_gram67_run : box27658_10_gram63_right.bind (run row27658Orientation.signs 21 0x90539540b184b19390539175917497409540b08350739053534140319540b38484715471437150714071) = box27658_10_gram67_run0 :=
  box27658_10_gram67_run0_eq

private def box27658_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram67_run0 0 0 0 7 (85674160617293) false).map Grid.toRows)
private def box27658_10_gram67_left : Option (Grid 12) := box27658_10_gram67_leftRows.map Grid.ofRows
private theorem box27658_10_gram67_left_eq : splitChild? row27658Orientation.signs box27658_10_gram67_run0 0 0 0 7 (85674160617293) false = box27658_10_gram67_left := by decide +kernel

private def box27658_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram67_run0 0 0 0 7 (85674160617293) true).map Grid.toRows)
private def box27658_10_gram67_right : Option (Grid 12) := box27658_10_gram67_rightRows.map Grid.ofRows
private theorem box27658_10_gram67_right_eq : splitChild? row27658Orientation.signs box27658_10_gram67_run0 0 0 0 7 (85674160617293) true = box27658_10_gram67_right := by decide +kernel

private def box27658_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram67_left.bind (run row27658Orientation.signs 32 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065bab296b6a59174b593b1939173925390536532b28140515341b6218270917097409540b38480736132b28143718271527150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_10_gram68_run0 : Option (Grid 12) := box27658_10_gram68_run0Rows.map Grid.ofRows
private theorem box27658_10_gram68_run0_eq : (box27658_10_gram67_left.bind (run row27658Orientation.signs 32 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065bab296b6a59174b593b1939173925390536532b28140515341b6218270917097409540b38480736132b28143718271527150714071b29092703270217097407310)) = box27658_10_gram68_run0 := by decide +kernel

private def box27658_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram68_run0.bind (run row27658Orientation.signs 29 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065ba))).map Grid.toRows)
private def box27658_10_gram68_run32 : Option (Grid 12) := box27658_10_gram68_run32Rows.map Grid.ofRows
private theorem box27658_10_gram68_run32_eq : (box27658_10_gram68_run0.bind (run row27658Orientation.signs 29 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065ba)) = box27658_10_gram68_run32 := by decide +kernel

private theorem box27658_10_gram68_run : box27658_10_gram67_left.bind (run row27658Orientation.signs 61 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065bab296b6a59174b593b1939173925390536532b28140515341b6218270917097409540b38480736132b28143718271527150714071b29092703270217097407310) = box27658_10_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065bab296b6a59174b593b1939173925390536532b28140515341b6218270917097409540b38480736132b28143718271527150714071b29092703270217097407310 box27658_10_gram68_run0_eq (box27658_10_gram68_run32_eq)

def box27658_10_gram68 : Tree 12 := .close 61 0x9563635265ba6395b593b352b621954065bab296b6a5b1936152b281b621927065bab296b6a59174b593b193917392539053b6219740954065bab296b6a59174b593b1939173925390536532b28140515341b6218270917097409540b38480736132b28143718271527150714071b29092703270217097407310
private theorem box27658_10_gram68_checked : box27658_10_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram68_run (by decide +kernel)

private def box27658_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram67_right.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053b2819740954065ba9174b593b193917392539053653261328271527153414031b29092702170974095402130b384617380739053763243715071407132707310))).map Grid.toRows)
private def box27658_10_gram69_run0 : Option (Grid 12) := box27658_10_gram69_run0Rows.map Grid.ofRows
private theorem box27658_10_gram69_run0_eq : (box27658_10_gram67_right.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053b2819740954065ba9174b593b193917392539053653261328271527153414031b29092702170974095402130b384617380739053763243715071407132707310)) = box27658_10_gram69_run0 := by decide +kernel

private def box27658_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram69_run0.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053))).map Grid.toRows)
private def box27658_10_gram69_run32 : Option (Grid 12) := box27658_10_gram69_run32Rows.map Grid.ofRows
private theorem box27658_10_gram69_run32_eq : (box27658_10_gram69_run0.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053)) = box27658_10_gram69_run32 := by decide +kernel

private def box27658_10_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram69_run32.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b621))).map Grid.toRows)
private def box27658_10_gram69_run64 : Option (Grid 12) := box27658_10_gram69_run64Rows.map Grid.ofRows
private theorem box27658_10_gram69_run64_eq : (box27658_10_gram69_run32.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b621)) = box27658_10_gram69_run64 := by decide +kernel

private def box27658_10_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram69_run64.bind (run row27658Orientation.signs 4 0x705252bab287a296))).map Grid.toRows)
private def box27658_10_gram69_run96 : Option (Grid 12) := box27658_10_gram69_run96Rows.map Grid.ofRows
private theorem box27658_10_gram69_run96_eq : (box27658_10_gram69_run64.bind (run row27658Orientation.signs 4 0x705252bab287a296)) = box27658_10_gram69_run96 := by decide +kernel

private theorem box27658_10_gram69_run : box27658_10_gram67_right.bind (run row27658Orientation.signs 100 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053b2819740954065ba9174b593b193917392539053653261328271527153414031b29092702170974095402130b384617380739053763243715071407132707310) = box27658_10_gram69_run96 :=
  run_from_eq row27658Orientation.signs 32 68 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053b2819740954065ba9174b593b193917392539053653261328271527153414031b29092702170974095402130b384617380739053763243715071407132707310 box27658_10_gram69_run0_eq (run_from_eq row27658Orientation.signs 32 36 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053 box27658_10_gram69_run32_eq (run_from_eq row27658Orientation.signs 32 4 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b621 box27658_10_gram69_run64_eq (box27658_10_gram69_run96_eq)))

def box27658_10_gram69 : Tree 12 := .close 100 0x705252bab287a296b7a5a763a953a352b790a3b9a296b593b083a952b352a950b2a5a263a352a052a3219270a3b9a9b6b6a5a265b593a351b6219740954065baa165b593b193b62165bab296b6a5b62165bab296b6a59053b281b621954065bab296b6a59174b593b19391739053b281b62192709740954065bab296b6a59174b593b19391739053b2819740954065ba9174b593b193917392539053653261328271527153414031b29092702170974095402130b384617380739053763243715071407132707310
private theorem box27658_10_gram69_checked : box27658_10_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram69_run (by decide +kernel)

def box27658_10_gram67 : Tree 12 := .split 21 0x90539540b184b19390539175917497409540b08350739053534140319540b38484715471437150714071 0 7 (85674160617293) box27658_10_gram68 box27658_10_gram69
private theorem box27658_10_gram67_checked : box27658_10_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram67_run box27658_10_gram67_left_eq box27658_10_gram67_right_eq box27658_10_gram68_checked box27658_10_gram69_checked

def box27658_10_gram63 : Tree 12 := .split 6 0x213080738071437032707310 1 7 (-109305216437153) box27658_10_gram64 box27658_10_gram67
private theorem box27658_10_gram63_checked : box27658_10_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram63_run box27658_10_gram63_left_eq box27658_10_gram63_right_eq box27658_10_gram64_checked box27658_10_gram67_checked

def box27658_10_gram55 : Tree 12 := .split 5 0xb3844350502154718071 0 7 (80104302276107) box27658_10_gram56 box27658_10_gram63
theorem box27658_10_gram55_checked : box27658_10_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram55_run box27658_10_gram55_left_eq box27658_10_gram55_right_eq box27658_10_gram56_checked box27658_10_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
