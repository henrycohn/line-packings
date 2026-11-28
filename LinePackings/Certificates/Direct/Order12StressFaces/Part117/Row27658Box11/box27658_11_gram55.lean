module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram54_left.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_11_gram55_run0 : Option (Grid 12) := box27658_11_gram55_run0Rows.map Grid.ofRows
private theorem box27658_11_gram55_run0_eq : (box27658_11_gram54_left.bind (run row27658Orientation.signs 1 0x5471)) = box27658_11_gram55_run0 := by decide +kernel

private theorem box27658_11_gram55_run : box27658_11_gram54_left.bind (run row27658Orientation.signs 1 0x5471) = box27658_11_gram55_run0 :=
  box27658_11_gram55_run0_eq

private def box27658_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram55_run0 0 0 0 7 (80576053334763) false).map Grid.toRows)
private def box27658_11_gram55_left : Option (Grid 12) := box27658_11_gram55_leftRows.map Grid.ofRows
private theorem box27658_11_gram55_left_eq : splitChild? row27658Orientation.signs box27658_11_gram55_run0 0 0 0 7 (80576053334763) false = box27658_11_gram55_left := by decide +kernel

private def box27658_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram55_run0 0 0 0 7 (80576053334763) true).map Grid.toRows)
private def box27658_11_gram55_right : Option (Grid 12) := box27658_11_gram55_rightRows.map Grid.ofRows
private theorem box27658_11_gram55_right_eq : splitChild? row27658Orientation.signs box27658_11_gram55_run0 0 0 0 7 (80576053334763) true = box27658_11_gram55_right := by decide +kernel

private def box27658_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram55_left.bind (run row27658Orientation.signs 7 0xb384865321305074407132707310))).map Grid.toRows)
private def box27658_11_gram56_run0 : Option (Grid 12) := box27658_11_gram56_run0Rows.map Grid.ofRows
private theorem box27658_11_gram56_run0_eq : (box27658_11_gram55_left.bind (run row27658Orientation.signs 7 0xb384865321305074407132707310)) = box27658_11_gram56_run0 := by decide +kernel

private theorem box27658_11_gram56_run : box27658_11_gram55_left.bind (run row27658Orientation.signs 7 0xb384865321305074407132707310) = box27658_11_gram56_run0 :=
  box27658_11_gram56_run0_eq

private def box27658_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram56_run0 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27658_11_gram56_left : Option (Grid 12) := box27658_11_gram56_leftRows.map Grid.ofRows
private theorem box27658_11_gram56_left_eq : splitChild? row27658Orientation.signs box27658_11_gram56_run0 0 0 1 7 (-109455238963111) false = box27658_11_gram56_left := by decide +kernel

private def box27658_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram56_run0 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27658_11_gram56_right : Option (Grid 12) := box27658_11_gram56_rightRows.map Grid.ofRows
private theorem box27658_11_gram56_right_eq : splitChild? row27658Orientation.signs box27658_11_gram56_run0 0 0 1 7 (-109455238963111) true = box27658_11_gram56_right := by decide +kernel

private def box27658_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram56_left.bind (run row27658Orientation.signs 16 0x9174b08390534051534197409540b38480735471437180715071407143707310))).map Grid.toRows)
private def box27658_11_gram57_run0 : Option (Grid 12) := box27658_11_gram57_run0Rows.map Grid.ofRows
private theorem box27658_11_gram57_run0_eq : (box27658_11_gram56_left.bind (run row27658Orientation.signs 16 0x9174b08390534051534197409540b38480735471437180715071407143707310)) = box27658_11_gram57_run0 := by decide +kernel

private theorem box27658_11_gram57_run : box27658_11_gram56_left.bind (run row27658Orientation.signs 16 0x9174b08390534051534197409540b38480735471437180715071407143707310) = box27658_11_gram57_run0 :=
  box27658_11_gram57_run0_eq

private def box27658_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram57_run0 0 0 0 7 (75068045041796) false).map Grid.toRows)
private def box27658_11_gram57_left : Option (Grid 12) := box27658_11_gram57_leftRows.map Grid.ofRows
private theorem box27658_11_gram57_left_eq : splitChild? row27658Orientation.signs box27658_11_gram57_run0 0 0 0 7 (75068045041796) false = box27658_11_gram57_left := by decide +kernel

private def box27658_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram57_run0 0 0 0 7 (75068045041796) true).map Grid.toRows)
private def box27658_11_gram57_right : Option (Grid 12) := box27658_11_gram57_rightRows.map Grid.ofRows
private theorem box27658_11_gram57_right_eq : splitChild? row27658Orientation.signs box27658_11_gram57_run0 0 0 0 7 (75068045041796) true = box27658_11_gram57_right := by decide +kernel

private def box27658_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram57_left.bind (run row27658Orientation.signs 32 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370427097409540b296b384b284b184b681b281425140518621847092708270b193917390738073613243718271527150714071b290927032709170217097407310))).map Grid.toRows)
private def box27658_11_gram58_run0 : Option (Grid 12) := box27658_11_gram58_run0Rows.map Grid.ofRows
private theorem box27658_11_gram58_run0_eq : (box27658_11_gram57_left.bind (run row27658Orientation.signs 32 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370427097409540b296b384b284b184b681b281425140518621847092708270b193917390738073613243718271527150714071b290927032709170217097407310)) = box27658_11_gram58_run0 := by decide +kernel

private def box27658_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram58_run0.bind (run row27658Orientation.signs 17 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370))).map Grid.toRows)
private def box27658_11_gram58_run32 : Option (Grid 12) := box27658_11_gram58_run32Rows.map Grid.ofRows
private theorem box27658_11_gram58_run32_eq : (box27658_11_gram58_run0.bind (run row27658Orientation.signs 17 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370)) = box27658_11_gram58_run32 := by decide +kernel

private theorem box27658_11_gram58_run : box27658_11_gram57_left.bind (run row27658Orientation.signs 49 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370427097409540b296b384b284b184b681b281425140518621847092708270b193917390738073613243718271527150714071b290927032709170217097407310) = box27658_11_gram58_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370427097409540b296b384b284b184b681b281425140518621847092708270b193917390738073613243718271527150714071b290927032709170217097407310 box27658_11_gram58_run0_eq (box27658_11_gram58_run32_eq)

def box27658_11_gram58 : Tree 12 := .close 49 0xb2a5a265b5936593956263529270954065bab384b284b59390735341b62184704370427097409540b296b384b284b184b681b281425140518621847092708270b193917390738073613243718271527150714071b290927032709170217097407310
private theorem box27658_11_gram58_checked : box27658_11_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram58_run (by decide +kernel)

private def box27658_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram57_right.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b19391739053b281b621974095409174b193917390536532b281534197409540b3849174b19391739053613243718271527150715341b290437092703270217097407310))).map Grid.toRows)
private def box27658_11_gram59_run0 : Option (Grid 12) := box27658_11_gram59_run0Rows.map Grid.ofRows
private theorem box27658_11_gram59_run0_eq : (box27658_11_gram57_right.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b19391739053b281b621974095409174b193917390536532b281534197409540b3849174b19391739053613243718271527150715341b290437092703270217097407310)) = box27658_11_gram59_run0 := by decide +kernel

private def box27658_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram59_run0.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b1939173))).map Grid.toRows)
private def box27658_11_gram59_run32 : Option (Grid 12) := box27658_11_gram59_run32Rows.map Grid.ofRows
private theorem box27658_11_gram59_run32_eq : (box27658_11_gram59_run0.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b1939173)) = box27658_11_gram59_run32 := by decide +kernel

private def box27658_11_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram59_run32.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b621))).map Grid.toRows)
private def box27658_11_gram59_run64 : Option (Grid 12) := box27658_11_gram59_run64Rows.map Grid.ofRows
private theorem box27658_11_gram59_run64_eq : (box27658_11_gram59_run32.bind (run row27658Orientation.signs 32 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b621)) = box27658_11_gram59_run64 := by decide +kernel

private def box27658_11_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram59_run64.bind (run row27658Orientation.signs 12 0x65ba6395b593925390539562b3526532b261b62165ba6395))).map Grid.toRows)
private def box27658_11_gram59_run96 : Option (Grid 12) := box27658_11_gram59_run96Rows.map Grid.ofRows
private theorem box27658_11_gram59_run96_eq : (box27658_11_gram59_run64.bind (run row27658Orientation.signs 12 0x65ba6395b593925390539562b3526532b261b62165ba6395)) = box27658_11_gram59_run96 := by decide +kernel

private theorem box27658_11_gram59_run : box27658_11_gram57_right.bind (run row27658Orientation.signs 108 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b19391739053b281b621974095409174b193917390536532b281534197409540b3849174b19391739053613243718271527150715341b290437092703270217097407310) = box27658_11_gram59_run96 :=
  run_from_eq row27658Orientation.signs 32 76 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b19391739053b281b621974095409174b193917390536532b281534197409540b3849174b19391739053613243718271527150715341b290437092703270217097407310 box27658_11_gram59_run0_eq (run_from_eq row27658Orientation.signs 32 44 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b1939173 box27658_11_gram59_run32_eq (run_from_eq row27658Orientation.signs 32 12 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b621 box27658_11_gram59_run64_eq (box27658_11_gram59_run96_eq)))

private def box27658_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram59_run96 0 0 1 7 (-112253881248378) false).map Grid.toRows)
private def box27658_11_gram59_left : Option (Grid 12) := box27658_11_gram59_leftRows.map Grid.ofRows
private theorem box27658_11_gram59_left_eq : splitChild? row27658Orientation.signs box27658_11_gram59_run96 0 0 1 7 (-112253881248378) false = box27658_11_gram59_left := by decide +kernel

private def box27658_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram59_run96 0 0 1 7 (-112253881248378) true).map Grid.toRows)
private def box27658_11_gram59_right : Option (Grid 12) := box27658_11_gram59_rightRows.map Grid.ofRows
private theorem box27658_11_gram59_right_eq : splitChild? row27658Orientation.signs box27658_11_gram59_run96 0 0 1 7 (-112253881248378) true = box27658_11_gram59_right := by decide +kernel

private def box27658_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram59_left.bind (run row27658Orientation.signs 7 0x9653956263525271327021707310))).map Grid.toRows)
private def box27658_11_gram60_run0 : Option (Grid 12) := box27658_11_gram60_run0Rows.map Grid.ofRows
private theorem box27658_11_gram60_run0_eq : (box27658_11_gram59_left.bind (run row27658Orientation.signs 7 0x9653956263525271327021707310)) = box27658_11_gram60_run0 := by decide +kernel

private theorem box27658_11_gram60_run : box27658_11_gram59_left.bind (run row27658Orientation.signs 7 0x9653956263525271327021707310) = box27658_11_gram60_run0 :=
  box27658_11_gram60_run0_eq

def box27658_11_gram60 : Tree 12 := .close 7 0x9653956263525271327021707310
private theorem box27658_11_gram60_checked : box27658_11_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram60_run (by decide +kernel)

private def box27658_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram59_right.bind (run row27658Orientation.signs 9 0x965395626352653252713270217095407310))).map Grid.toRows)
private def box27658_11_gram61_run0 : Option (Grid 12) := box27658_11_gram61_run0Rows.map Grid.ofRows
private theorem box27658_11_gram61_run0_eq : (box27658_11_gram59_right.bind (run row27658Orientation.signs 9 0x965395626352653252713270217095407310)) = box27658_11_gram61_run0 := by decide +kernel

private theorem box27658_11_gram61_run : box27658_11_gram59_right.bind (run row27658Orientation.signs 9 0x965395626352653252713270217095407310) = box27658_11_gram61_run0 :=
  box27658_11_gram61_run0_eq

def box27658_11_gram61 : Tree 12 := .close 9 0x965395626352653252713270217095407310
private theorem box27658_11_gram61_checked : box27658_11_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram61_run (by decide +kernel)

def box27658_11_gram59 : Tree 12 := .split 108 0x65ba6395b593925390539562b3526532b261b62165ba6395b593b193b3526152b261b62165bab6a56152b621927065ba6152b62165ba6152b62165bab5936152b281b621954065bab296b6a5b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b6219740954065bab296b6a59174b593b19391739053b281b62192709740954065ba9174b593b19391739053b281b621974095409174b193917390536532b281534197409540b3849174b19391739053613243718271527150715341b290437092703270217097407310 1 7 (-112253881248378) box27658_11_gram60 box27658_11_gram61
private theorem box27658_11_gram59_checked : box27658_11_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram59_run box27658_11_gram59_left_eq box27658_11_gram59_right_eq box27658_11_gram60_checked box27658_11_gram61_checked

def box27658_11_gram57 : Tree 12 := .split 16 0x9174b08390534051534197409540b38480735471437180715071407143707310 0 7 (75068045041796) box27658_11_gram58 box27658_11_gram59
private theorem box27658_11_gram57_checked : box27658_11_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram57_run box27658_11_gram57_left_eq box27658_11_gram57_right_eq box27658_11_gram58_checked box27658_11_gram59_checked

private def box27658_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram56_right.bind (run row27658Orientation.signs 23 0xb1939175917497409540b384905340515341b29043509540b084b083807384715471437150714071502121707310))).map Grid.toRows)
private def box27658_11_gram62_run0 : Option (Grid 12) := box27658_11_gram62_run0Rows.map Grid.ofRows
private theorem box27658_11_gram62_run0_eq : (box27658_11_gram56_right.bind (run row27658Orientation.signs 23 0xb1939175917497409540b384905340515341b29043509540b084b083807384715471437150714071502121707310)) = box27658_11_gram62_run0 := by decide +kernel

private theorem box27658_11_gram62_run : box27658_11_gram56_right.bind (run row27658Orientation.signs 23 0xb1939175917497409540b384905340515341b29043509540b084b083807384715471437150714071502121707310) = box27658_11_gram62_run0 :=
  box27658_11_gram62_run0_eq

private def box27658_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram62_run0 0 0 0 7 (75068045041796) false).map Grid.toRows)
private def box27658_11_gram62_left : Option (Grid 12) := box27658_11_gram62_leftRows.map Grid.ofRows
private theorem box27658_11_gram62_left_eq : splitChild? row27658Orientation.signs box27658_11_gram62_run0 0 0 0 7 (75068045041796) false = box27658_11_gram62_left := by decide +kernel

private def box27658_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram62_run0 0 0 0 7 (75068045041796) true).map Grid.toRows)
private def box27658_11_gram62_right : Option (Grid 12) := box27658_11_gram62_rightRows.map Grid.ofRows
private theorem box27658_11_gram62_right_eq : splitChild? row27658Orientation.signs box27658_11_gram62_run0 0 0 0 7 (75068045041796) true = box27658_11_gram62_right := by decide +kernel

private def box27658_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram62_left.bind (run row27658Orientation.signs 32 0x6593956395626352954065ba5341b6214370b540b284b184b084819392536132b281425140519870847082703210b18490738073827152715071217097407310))).map Grid.toRows)
private def box27658_11_gram63_run0 : Option (Grid 12) := box27658_11_gram63_run0Rows.map Grid.ofRows
private theorem box27658_11_gram63_run0_eq : (box27658_11_gram62_left.bind (run row27658Orientation.signs 32 0x6593956395626352954065ba5341b6214370b540b284b184b084819392536132b281425140519870847082703210b18490738073827152715071217097407310)) = box27658_11_gram63_run0 := by decide +kernel

private theorem box27658_11_gram63_run : box27658_11_gram62_left.bind (run row27658Orientation.signs 32 0x6593956395626352954065ba5341b6214370b540b284b184b084819392536132b281425140519870847082703210b18490738073827152715071217097407310) = box27658_11_gram63_run0 :=
  box27658_11_gram63_run0_eq

def box27658_11_gram63 : Tree 12 := .close 32 0x6593956395626352954065ba5341b6214370b540b284b184b084819392536132b281425140519870847082703210b18490738073827152715071217097407310
private theorem box27658_11_gram63_checked : box27658_11_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram63_run (by decide +kernel)

private def box27658_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram62_right.bind (run row27658Orientation.signs 32 0x9653956263529270974065bab6a5b593905365325341b6214370954065bab296b284b184b5939053b681b281425140515341862184709270827095408130b384b184807390536132437182715271807150714370327021707310))).map Grid.toRows)
private def box27658_11_gram64_run0 : Option (Grid 12) := box27658_11_gram64_run0Rows.map Grid.ofRows
private theorem box27658_11_gram64_run0_eq : (box27658_11_gram62_right.bind (run row27658Orientation.signs 32 0x9653956263529270974065bab6a5b593905365325341b6214370954065bab296b284b184b5939053b681b281425140515341862184709270827095408130b384b184807390536132437182715271807150714370327021707310)) = box27658_11_gram64_run0 := by decide +kernel

private def box27658_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram64_run0.bind (run row27658Orientation.signs 13 0x9653956263529270974065bab6a5b593905365325341b6214370))).map Grid.toRows)
private def box27658_11_gram64_run32 : Option (Grid 12) := box27658_11_gram64_run32Rows.map Grid.ofRows
private theorem box27658_11_gram64_run32_eq : (box27658_11_gram64_run0.bind (run row27658Orientation.signs 13 0x9653956263529270974065bab6a5b593905365325341b6214370)) = box27658_11_gram64_run32 := by decide +kernel

private theorem box27658_11_gram64_run : box27658_11_gram62_right.bind (run row27658Orientation.signs 45 0x9653956263529270974065bab6a5b593905365325341b6214370954065bab296b284b184b5939053b681b281425140515341862184709270827095408130b384b184807390536132437182715271807150714370327021707310) = box27658_11_gram64_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x9653956263529270974065bab6a5b593905365325341b6214370954065bab296b284b184b5939053b681b281425140515341862184709270827095408130b384b184807390536132437182715271807150714370327021707310 box27658_11_gram64_run0_eq (box27658_11_gram64_run32_eq)

def box27658_11_gram64 : Tree 12 := .close 45 0x9653956263529270974065bab6a5b593905365325341b6214370954065bab296b284b184b5939053b681b281425140515341862184709270827095408130b384b184807390536132437182715271807150714370327021707310
private theorem box27658_11_gram64_checked : box27658_11_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram64_run (by decide +kernel)

def box27658_11_gram62 : Tree 12 := .split 23 0xb1939175917497409540b384905340515341b29043509540b084b083807384715471437150714071502121707310 0 7 (75068045041796) box27658_11_gram63 box27658_11_gram64
private theorem box27658_11_gram62_checked : box27658_11_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram62_run box27658_11_gram62_left_eq box27658_11_gram62_right_eq box27658_11_gram63_checked box27658_11_gram64_checked

def box27658_11_gram56 : Tree 12 := .split 7 0xb384865321305074407132707310 1 7 (-109455238963111) box27658_11_gram57 box27658_11_gram62
private theorem box27658_11_gram56_checked : box27658_11_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram56_run box27658_11_gram56_left_eq box27658_11_gram56_right_eq box27658_11_gram57_checked box27658_11_gram62_checked

private def box27658_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram55_right.bind (run row27658Orientation.signs 5 0x21308071437032707310))).map Grid.toRows)
private def box27658_11_gram65_run0 : Option (Grid 12) := box27658_11_gram65_run0Rows.map Grid.ofRows
private theorem box27658_11_gram65_run0_eq : (box27658_11_gram55_right.bind (run row27658Orientation.signs 5 0x21308071437032707310)) = box27658_11_gram65_run0 := by decide +kernel

private theorem box27658_11_gram65_run : box27658_11_gram55_right.bind (run row27658Orientation.signs 5 0x21308071437032707310) = box27658_11_gram65_run0 :=
  box27658_11_gram65_run0_eq

private def box27658_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram65_run0 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27658_11_gram65_left : Option (Grid 12) := box27658_11_gram65_leftRows.map Grid.ofRows
private theorem box27658_11_gram65_left_eq : splitChild? row27658Orientation.signs box27658_11_gram65_run0 0 0 1 7 (-109455238963111) false = box27658_11_gram65_left := by decide +kernel

private def box27658_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram65_run0 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27658_11_gram65_right : Option (Grid 12) := box27658_11_gram65_rightRows.map Grid.ofRows
private theorem box27658_11_gram65_right_eq : splitChild? row27658Orientation.signs box27658_11_gram65_run0 0 0 1 7 (-109455238963111) true = box27658_11_gram65_right := by decide +kernel

private def box27658_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram65_left.bind (run row27658Orientation.signs 27 0x65bab6a5b59395409053b2909270974095409140b0836573905340515341504140319540b38486737632547143718271507132707310))).map Grid.toRows)
private def box27658_11_gram66_run0 : Option (Grid 12) := box27658_11_gram66_run0Rows.map Grid.ofRows
private theorem box27658_11_gram66_run0_eq : (box27658_11_gram65_left.bind (run row27658Orientation.signs 27 0x65bab6a5b59395409053b2909270974095409140b0836573905340515341504140319540b38486737632547143718271507132707310)) = box27658_11_gram66_run0 := by decide +kernel

private theorem box27658_11_gram66_run : box27658_11_gram65_left.bind (run row27658Orientation.signs 27 0x65bab6a5b59395409053b2909270974095409140b0836573905340515341504140319540b38486737632547143718271507132707310) = box27658_11_gram66_run0 :=
  box27658_11_gram66_run0_eq

private def box27658_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram66_run0 0 0 0 7 (86084061627729) false).map Grid.toRows)
private def box27658_11_gram66_left : Option (Grid 12) := box27658_11_gram66_leftRows.map Grid.ofRows
private theorem box27658_11_gram66_left_eq : splitChild? row27658Orientation.signs box27658_11_gram66_run0 0 0 0 7 (86084061627729) false = box27658_11_gram66_left := by decide +kernel

private def box27658_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram66_run0 0 0 0 7 (86084061627729) true).map Grid.toRows)
private def box27658_11_gram66_right : Option (Grid 12) := box27658_11_gram66_rightRows.map Grid.ofRows
private theorem box27658_11_gram66_right_eq : splitChild? row27658Orientation.signs box27658_11_gram66_run0 0 0 0 7 (86084061627729) true = box27658_11_gram66_right := by decide +kernel

private def box27658_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram66_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173507392539053763265326132b281425140515341403121709740954021306397b3849174b1938273527391736173807350739053763243715071327097407310))).map Grid.toRows)
private def box27658_11_gram67_run0 : Option (Grid 12) := box27658_11_gram67_run0Rows.map Grid.ofRows
private theorem box27658_11_gram67_run0_eq : (box27658_11_gram66_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173507392539053763265326132b281425140515341403121709740954021306397b3849174b1938273527391736173807350739053763243715071327097407310)) = box27658_11_gram67_run0 := by decide +kernel

private def box27658_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram67_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173))).map Grid.toRows)
private def box27658_11_gram67_run32 : Option (Grid 12) := box27658_11_gram67_run32Rows.map Grid.ofRows
private theorem box27658_11_gram67_run32_eq : (box27658_11_gram67_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173)) = box27658_11_gram67_run32 := by decide +kernel

private def box27658_11_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram67_run32.bind (run row27658Orientation.signs 28 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b08391737653))).map Grid.toRows)
private def box27658_11_gram67_run64 : Option (Grid 12) := box27658_11_gram67_run64Rows.map Grid.ofRows
private theorem box27658_11_gram67_run64_eq : (box27658_11_gram67_run32.bind (run row27658Orientation.signs 28 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b08391737653)) = box27658_11_gram67_run64 := by decide +kernel

private theorem box27658_11_gram67_run : box27658_11_gram66_left.bind (run row27658Orientation.signs 92 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173507392539053763265326132b281425140515341403121709740954021306397b3849174b1938273527391736173807350739053763243715071327097407310) = box27658_11_gram67_run64 :=
  run_from_eq row27658Orientation.signs 32 60 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173507392539053763265326132b281425140515341403121709740954021306397b3849174b1938273527391736173807350739053763243715071327097407310 box27658_11_gram67_run0_eq (run_from_eq row27658Orientation.signs 32 28 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173 box27658_11_gram67_run32_eq (box27658_11_gram67_run64_eq))

def box27658_11_gram67 : Tree 12 := .close 92 0xb186b176b6a5617586b465a3b593a35276326532613286b16451b6218621b740954086b9a3b96397a9b6b6a5a265b593b193b0839173765390536452b3526152763265326132b281b2619740954065ba6397b6a59174b593905376326532b621987042709740954065ba6397b296b6a5b593b19352739173507392539053763265326132b281425140515341403121709740954021306397b3849174b1938273527391736173807350739053763243715071327097407310
private theorem box27658_11_gram67_checked : box27658_11_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram67_run (by decide +kernel)

private def box27658_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram66_right.bind (run row27658Orientation.signs 23 0xa26565a36573a253a35276325341a3b96397a9b6b6a5a265b384b593657352737632437153414370327097407310))).map Grid.toRows)
private def box27658_11_gram68_run0 : Option (Grid 12) := box27658_11_gram68_run0Rows.map Grid.ofRows
private theorem box27658_11_gram68_run0_eq : (box27658_11_gram66_right.bind (run row27658Orientation.signs 23 0xa26565a36573a253a35276325341a3b96397a9b6b6a5a265b384b593657352737632437153414370327097407310)) = box27658_11_gram68_run0 := by decide +kernel

private theorem box27658_11_gram68_run : box27658_11_gram66_right.bind (run row27658Orientation.signs 23 0xa26565a36573a253a35276325341a3b96397a9b6b6a5a265b384b593657352737632437153414370327097407310) = box27658_11_gram68_run0 :=
  box27658_11_gram68_run0_eq

def box27658_11_gram68 : Tree 12 := .close 23 0xa26565a36573a253a35276325341a3b96397a9b6b6a5a265b384b593657352737632437153414370327097407310
private theorem box27658_11_gram68_checked : box27658_11_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram68_run (by decide +kernel)

def box27658_11_gram66 : Tree 12 := .split 27 0x65bab6a5b59395409053b2909270974095409140b0836573905340515341504140319540b38486737632547143718271507132707310 0 7 (86084061627729) box27658_11_gram67 box27658_11_gram68
private theorem box27658_11_gram66_checked : box27658_11_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram66_run box27658_11_gram66_left_eq box27658_11_gram66_right_eq box27658_11_gram67_checked box27658_11_gram68_checked

private def box27658_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram65_right.bind (run row27658Orientation.signs 19 0x9540b184b1939053954091749173905397409540b083507353414031b3848471547143715071))).map Grid.toRows)
private def box27658_11_gram69_run0 : Option (Grid 12) := box27658_11_gram69_run0Rows.map Grid.ofRows
private theorem box27658_11_gram69_run0_eq : (box27658_11_gram65_right.bind (run row27658Orientation.signs 19 0x9540b184b1939053954091749173905397409540b083507353414031b3848471547143715071)) = box27658_11_gram69_run0 := by decide +kernel

private theorem box27658_11_gram69_run : box27658_11_gram65_right.bind (run row27658Orientation.signs 19 0x9540b184b1939053954091749173905397409540b083507353414031b3848471547143715071) = box27658_11_gram69_run0 :=
  box27658_11_gram69_run0_eq

private def box27658_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram69_run0 0 0 0 7 (86084061627729) false).map Grid.toRows)
private def box27658_11_gram69_left : Option (Grid 12) := box27658_11_gram69_leftRows.map Grid.ofRows
private theorem box27658_11_gram69_left_eq : splitChild? row27658Orientation.signs box27658_11_gram69_run0 0 0 0 7 (86084061627729) false = box27658_11_gram69_left := by decide +kernel

private def box27658_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram69_run0 0 0 0 7 (86084061627729) true).map Grid.toRows)
private def box27658_11_gram69_right : Option (Grid 12) := box27658_11_gram69_rightRows.map Grid.ofRows
private theorem box27658_11_gram69_right_eq : splitChild? row27658Orientation.signs box27658_11_gram69_run0 0 0 0 7 (86084061627729) true = box27658_11_gram69_right := by decide +kernel

private def box27658_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram69_left.bind (run row27658Orientation.signs 32 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b19391739053b281b6219270974095409174b19391739053653240515341917097409540b3849053a0526132b28143718271527150714071b2909270327021707310))).map Grid.toRows)
private def box27658_11_gram70_run0 : Option (Grid 12) := box27658_11_gram70_run0Rows.map Grid.ofRows
private theorem box27658_11_gram70_run0_eq : (box27658_11_gram69_left.bind (run row27658Orientation.signs 32 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b19391739053b281b6219270974095409174b19391739053653240515341917097409540b3849053a0526132b28143718271527150714071b2909270327021707310)) = box27658_11_gram70_run0 := by decide +kernel

private def box27658_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram70_run0.bind (run row27658Orientation.signs 32 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b193))).map Grid.toRows)
private def box27658_11_gram70_run32 : Option (Grid 12) := box27658_11_gram70_run32Rows.map Grid.ofRows
private theorem box27658_11_gram70_run32_eq : (box27658_11_gram70_run0.bind (run row27658Orientation.signs 32 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b193)) = box27658_11_gram70_run32 := by decide +kernel

private def box27658_11_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram70_run32.bind (run row27658Orientation.signs 29 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351))).map Grid.toRows)
private def box27658_11_gram70_run64 : Option (Grid 12) := box27658_11_gram70_run64Rows.map Grid.ofRows
private theorem box27658_11_gram70_run64_eq : (box27658_11_gram70_run32.bind (run row27658Orientation.signs 29 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351)) = box27658_11_gram70_run64 := by decide +kernel

private theorem box27658_11_gram70_run : box27658_11_gram69_left.bind (run row27658Orientation.signs 93 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b19391739053b281b6219270974095409174b19391739053653240515341917097409540b3849053a0526132b28143718271527150714071b2909270327021707310) = box27658_11_gram70_run64 :=
  run_from_eq row27658Orientation.signs 32 61 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b19391739053b281b6219270974095409174b19391739053653240515341917097409540b3849053a0526132b28143718271527150714071b2909270327021707310 box27658_11_gram70_run0_eq (run_from_eq row27658Orientation.signs 32 29 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b193 box27658_11_gram70_run32_eq (box27658_11_gram70_run64_eq))

def box27658_11_gram70 : Tree 12 := .close 93 0x653265ba32b8b5a6b3a6b6a5b2a563953295a365a2659265b59365939562b352a3526352b621a321954065bab296b6a5a2659265a1656152a351b62165bab296b6a5a1526152b62165bab296a296b6a5b281b621927065bab296b6a5b593b19391739053b281b6219270a9509740954065bab2969174b593b19391739053b281b6219270974095409174b19391739053653240515341917097409540b3849053a0526132b28143718271527150714071b2909270327021707310
private theorem box27658_11_gram70_checked : box27658_11_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram70_run (by decide +kernel)

private def box27658_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram69_right.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281927065bab6a59174b593b193917397409540917490539740954065326132827153414031b290927021702130b384527361739053437150715341437032707310))).map Grid.toRows)
private def box27658_11_gram71_run0 : Option (Grid 12) := box27658_11_gram71_run0Rows.map Grid.ofRows
private theorem box27658_11_gram71_run0_eq : (box27658_11_gram69_right.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281927065bab6a59174b593b193917397409540917490539740954065326132827153414031b290927021702130b384527361739053437150715341437032707310)) = box27658_11_gram71_run0 := by decide +kernel

private def box27658_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram71_run0.bind (run row27658Orientation.signs 17 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281))).map Grid.toRows)
private def box27658_11_gram71_run32 : Option (Grid 12) := box27658_11_gram71_run32Rows.map Grid.ofRows
private theorem box27658_11_gram71_run32_eq : (box27658_11_gram71_run0.bind (run row27658Orientation.signs 17 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281)) = box27658_11_gram71_run32 := by decide +kernel

private theorem box27658_11_gram71_run : box27658_11_gram69_right.bind (run row27658Orientation.signs 49 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281927065bab6a59174b593b193917397409540917490539740954065326132827153414031b290927021702130b384527361739053437150715341437032707310) = box27658_11_gram71_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281927065bab6a59174b593b193917397409540917490539740954065326132827153414031b290927021702130b384527361739053437150715341437032707310 box27658_11_gram71_run0_eq (box27658_11_gram71_run32_eq)

private def box27658_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram71_run32 0 0 1 7 (-106656596677844) false).map Grid.toRows)
private def box27658_11_gram71_left : Option (Grid 12) := box27658_11_gram71_leftRows.map Grid.ofRows
private theorem box27658_11_gram71_left_eq : splitChild? row27658Orientation.signs box27658_11_gram71_run32 0 0 1 7 (-106656596677844) false = box27658_11_gram71_left := by decide +kernel

private def box27658_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram71_run32 0 0 1 7 (-106656596677844) true).map Grid.toRows)
private def box27658_11_gram71_right : Option (Grid 12) := box27658_11_gram71_rightRows.map Grid.ofRows
private theorem box27658_11_gram71_right_eq : splitChild? row27658Orientation.signs box27658_11_gram71_run32 0 0 1 7 (-106656596677844) true = box27658_11_gram71_right := by decide +kernel

private def box27658_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram71_left.bind (run row27658Orientation.signs 32 0x21bab287b187a296b7a5a975a175b593b193a763a7539253a35276325341a321b7909540a3b96397a9b6b6a5b695a265a165b384b0836573827352739173763254714371507132707310))).map Grid.toRows)
private def box27658_11_gram72_run0 : Option (Grid 12) := box27658_11_gram72_run0Rows.map Grid.ofRows
private theorem box27658_11_gram72_run0_eq : (box27658_11_gram71_left.bind (run row27658Orientation.signs 32 0x21bab287b187a296b7a5a975a175b593b193a763a7539253a35276325341a321b7909540a3b96397a9b6b6a5b695a265a165b384b0836573827352739173763254714371507132707310)) = box27658_11_gram72_run0 := by decide +kernel

private def box27658_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram72_run0.bind (run row27658Orientation.signs 5 0x21bab287b187a296b7a5))).map Grid.toRows)
private def box27658_11_gram72_run32 : Option (Grid 12) := box27658_11_gram72_run32Rows.map Grid.ofRows
private theorem box27658_11_gram72_run32_eq : (box27658_11_gram72_run0.bind (run row27658Orientation.signs 5 0x21bab287b187a296b7a5)) = box27658_11_gram72_run32 := by decide +kernel

private theorem box27658_11_gram72_run : box27658_11_gram71_left.bind (run row27658Orientation.signs 37 0x21bab287b187a296b7a5a975a175b593b193a763a7539253a35276325341a321b7909540a3b96397a9b6b6a5b695a265a165b384b0836573827352739173763254714371507132707310) = box27658_11_gram72_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x21bab287b187a296b7a5a975a175b593b193a763a7539253a35276325341a321b7909540a3b96397a9b6b6a5b695a265a165b384b0836573827352739173763254714371507132707310 box27658_11_gram72_run0_eq (box27658_11_gram72_run32_eq)

def box27658_11_gram72 : Tree 12 := .close 37 0x21bab287b187a296b7a5a975a175b593b193a763a7539253a35276325341a321b7909540a3b96397a9b6b6a5b695a265a165b384b0836573827352739173763254714371507132707310
private theorem box27658_11_gram72_checked : box27658_11_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram72_run (by decide +kernel)

private def box27658_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram71_right.bind (run row27658Orientation.signs 27 0x9562954065bab593925390535341b6219540b2a5a265b384b184b1939173905365326132b28184715471437182715271507140712170))).map Grid.toRows)
private def box27658_11_gram73_run0 : Option (Grid 12) := box27658_11_gram73_run0Rows.map Grid.ofRows
private theorem box27658_11_gram73_run0_eq : (box27658_11_gram71_right.bind (run row27658Orientation.signs 27 0x9562954065bab593925390535341b6219540b2a5a265b384b184b1939173905365326132b28184715471437182715271507140712170)) = box27658_11_gram73_run0 := by decide +kernel

private theorem box27658_11_gram73_run : box27658_11_gram71_right.bind (run row27658Orientation.signs 27 0x9562954065bab593925390535341b6219540b2a5a265b384b184b1939173905365326132b28184715471437182715271507140712170) = box27658_11_gram73_run0 :=
  box27658_11_gram73_run0_eq

def box27658_11_gram73 : Tree 12 := .close 27 0x9562954065bab593925390535341b6219540b2a5a265b384b184b1939173905365326132b28184715471437182715271507140712170
private theorem box27658_11_gram73_checked : box27658_11_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram73_run (by decide +kernel)

def box27658_11_gram71 : Tree 12 := .split 49 0x65bab621b296b6a5b62165bab296b593b62192709540b296b6a5b19392539053b281927065bab6a59174b593b193917397409540917490539740954065326132827153414031b290927021702130b384527361739053437150715341437032707310 1 7 (-106656596677844) box27658_11_gram72 box27658_11_gram73
private theorem box27658_11_gram71_checked : box27658_11_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram71_run box27658_11_gram71_left_eq box27658_11_gram71_right_eq box27658_11_gram72_checked box27658_11_gram73_checked

def box27658_11_gram69 : Tree 12 := .split 19 0x9540b184b1939053954091749173905397409540b083507353414031b3848471547143715071 0 7 (86084061627729) box27658_11_gram70 box27658_11_gram71
private theorem box27658_11_gram69_checked : box27658_11_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram69_run box27658_11_gram69_left_eq box27658_11_gram69_right_eq box27658_11_gram70_checked box27658_11_gram71_checked

def box27658_11_gram65 : Tree 12 := .split 5 0x21308071437032707310 1 7 (-109455238963111) box27658_11_gram66 box27658_11_gram69
private theorem box27658_11_gram65_checked : box27658_11_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram65_run box27658_11_gram65_left_eq box27658_11_gram65_right_eq box27658_11_gram66_checked box27658_11_gram69_checked

def box27658_11_gram55 : Tree 12 := .split 1 0x5471 0 7 (80576053334763) box27658_11_gram56 box27658_11_gram65
theorem box27658_11_gram55_checked : box27658_11_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram55_run box27658_11_gram55_left_eq box27658_11_gram55_right_eq box27658_11_gram56_checked box27658_11_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
