module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_2_gram58_run : box27658_2_gram50_right.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram50_right :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram50_right

private def box27658_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram50_right 0 0 1 7 (-81933681316945) false).map Grid.toRows)
private def box27658_2_gram58_left : Option (Grid 12) := box27658_2_gram58_leftRows.map Grid.ofRows
private theorem box27658_2_gram58_left_eq : splitChild? row27658Orientation.signs box27658_2_gram50_right 0 0 1 7 (-81933681316945) false = box27658_2_gram58_left := by decide +kernel

private def box27658_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram50_right 0 0 1 7 (-81933681316945) true).map Grid.toRows)
private def box27658_2_gram58_right : Option (Grid 12) := box27658_2_gram58_rightRows.map Grid.ofRows
private theorem box27658_2_gram58_right_eq : splitChild? row27658Orientation.signs box27658_2_gram50_right 0 0 1 7 (-81933681316945) true = box27658_2_gram58_right := by decide +kernel

private def box27658_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram58_left.bind (run row27658Orientation.signs 5 0x97539540547180715071))).map Grid.toRows)
private def box27658_2_gram59_run0 : Option (Grid 12) := box27658_2_gram59_run0Rows.map Grid.ofRows
private theorem box27658_2_gram59_run0_eq : (box27658_2_gram58_left.bind (run row27658Orientation.signs 5 0x97539540547180715071)) = box27658_2_gram59_run0 := by decide +kernel

private theorem box27658_2_gram59_run : box27658_2_gram58_left.bind (run row27658Orientation.signs 5 0x97539540547180715071) = box27658_2_gram59_run0 :=
  box27658_2_gram59_run0_eq

private def box27658_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram59_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27658_2_gram59_left : Option (Grid 12) := box27658_2_gram59_leftRows.map Grid.ofRows
private theorem box27658_2_gram59_left_eq : splitChild? row27658Orientation.signs box27658_2_gram59_run0 0 0 0 7 (98503444083134) false = box27658_2_gram59_left := by decide +kernel

private def box27658_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram59_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27658_2_gram59_right : Option (Grid 12) := box27658_2_gram59_rightRows.map Grid.ofRows
private theorem box27658_2_gram59_right_eq : splitChild? row27658Orientation.signs box27658_2_gram59_run0 0 0 0 7 (98503444083134) true = box27658_2_gram59_right := by decide +kernel

private def box27658_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram59_left.bind (run row27658Orientation.signs 5 0x21309174327097407310))).map Grid.toRows)
private def box27658_2_gram60_run0 : Option (Grid 12) := box27658_2_gram60_run0Rows.map Grid.ofRows
private theorem box27658_2_gram60_run0_eq : (box27658_2_gram59_left.bind (run row27658Orientation.signs 5 0x21309174327097407310)) = box27658_2_gram60_run0 := by decide +kernel

private theorem box27658_2_gram60_run : box27658_2_gram59_left.bind (run row27658Orientation.signs 5 0x21309174327097407310) = box27658_2_gram60_run0 :=
  box27658_2_gram60_run0_eq

private def box27658_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram60_run0 0 0 1 7 (-92963706549121) false).map Grid.toRows)
private def box27658_2_gram60_left : Option (Grid 12) := box27658_2_gram60_leftRows.map Grid.ofRows
private theorem box27658_2_gram60_left_eq : splitChild? row27658Orientation.signs box27658_2_gram60_run0 0 0 1 7 (-92963706549121) false = box27658_2_gram60_left := by decide +kernel

private def box27658_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram60_run0 0 0 1 7 (-92963706549121) true).map Grid.toRows)
private def box27658_2_gram60_right : Option (Grid 12) := box27658_2_gram60_rightRows.map Grid.ofRows
private theorem box27658_2_gram60_right_eq : splitChild? row27658Orientation.signs box27658_2_gram60_run0 0 0 1 7 (-92963706549121) true = box27658_2_gram60_right := by decide +kernel

private def box27658_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram60_left.bind (run row27658Orientation.signs 10 0x85412130b3846152653254715071437032707310))).map Grid.toRows)
private def box27658_2_gram61_run0 : Option (Grid 12) := box27658_2_gram61_run0Rows.map Grid.ofRows
private theorem box27658_2_gram61_run0_eq : (box27658_2_gram60_left.bind (run row27658Orientation.signs 10 0x85412130b3846152653254715071437032707310)) = box27658_2_gram61_run0 := by decide +kernel

private theorem box27658_2_gram61_run : box27658_2_gram60_left.bind (run row27658Orientation.signs 10 0x85412130b3846152653254715071437032707310) = box27658_2_gram61_run0 :=
  box27658_2_gram61_run0_eq

private def box27658_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram61_run0 0 0 0 7 (92592735928902) false).map Grid.toRows)
private def box27658_2_gram61_left : Option (Grid 12) := box27658_2_gram61_leftRows.map Grid.ofRows
private theorem box27658_2_gram61_left_eq : splitChild? row27658Orientation.signs box27658_2_gram61_run0 0 0 0 7 (92592735928902) false = box27658_2_gram61_left := by decide +kernel

private def box27658_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram61_run0 0 0 0 7 (92592735928902) true).map Grid.toRows)
private def box27658_2_gram61_right : Option (Grid 12) := box27658_2_gram61_rightRows.map Grid.ofRows
private theorem box27658_2_gram61_right_eq : splitChild? row27658Orientation.signs box27658_2_gram61_run0 0 0 0 7 (92592735928902) true = box27658_2_gram61_right := by decide +kernel

private def box27658_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram61_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b084867365328132b281507153418621b690b29084704370927082704270b1709840b540b0845074b0838073607386728072763261324371827152714071327021707310))).map Grid.toRows)
private def box27658_2_gram62_run0 : Option (Grid 12) := box27658_2_gram62_run0Rows.map Grid.ofRows
private theorem box27658_2_gram62_run0_eq : (box27658_2_gram61_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b084867365328132b281507153418621b690b29084704370927082704270b1709840b540b0845074b0838073607386728072763261324371827152714071327021707310)) = box27658_2_gram62_run0 := by decide +kernel

private def box27658_2_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram62_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b0848673))).map Grid.toRows)
private def box27658_2_gram62_run32 : Option (Grid 12) := box27658_2_gram62_run32Rows.map Grid.ofRows
private theorem box27658_2_gram62_run32_eq : (box27658_2_gram62_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b0848673)) = box27658_2_gram62_run32 := by decide +kernel

private theorem box27658_2_gram62_run : box27658_2_gram61_left.bind (run row27658Orientation.signs 47 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b084867365328132b281507153418621b690b29084704370927082704270b1709840b540b0845074b0838073607386728072763261324371827152714071327021707310) = box27658_2_gram62_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b084867365328132b281507153418621b690b29084704370927082704270b1709840b540b0845074b0838073607386728072763261324371827152714071327021707310 box27658_2_gram62_run0_eq (box27658_2_gram62_run32_eq)

def box27658_2_gram62 : Tree 12 := .close 47 0xb186b176b6a56152b621b740b54065ba86b9b296b6a5b284b184b084867365328132b281507153418621b690b29084704370927082704270b1709840b540b0845074b0838073607386728072763261324371827152714071327021707310
private theorem box27658_2_gram62_checked : box27658_2_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram62_run (by decide +kernel)

private def box27658_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram61_right.bind (run row27658Orientation.signs 19 0x9540b19350735341b2909740b5402130b384b084b08380734371807150714071927032707310))).map Grid.toRows)
private def box27658_2_gram63_run0 : Option (Grid 12) := box27658_2_gram63_run0Rows.map Grid.ofRows
private theorem box27658_2_gram63_run0_eq : (box27658_2_gram61_right.bind (run row27658Orientation.signs 19 0x9540b19350735341b2909740b5402130b384b084b08380734371807150714071927032707310)) = box27658_2_gram63_run0 := by decide +kernel

private theorem box27658_2_gram63_run : box27658_2_gram61_right.bind (run row27658Orientation.signs 19 0x9540b19350735341b2909740b5402130b384b084b08380734371807150714071927032707310) = box27658_2_gram63_run0 :=
  box27658_2_gram63_run0_eq

private def box27658_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram63_run0 0 0 1 7 (-98478719165209) false).map Grid.toRows)
private def box27658_2_gram63_left : Option (Grid 12) := box27658_2_gram63_leftRows.map Grid.ofRows
private theorem box27658_2_gram63_left_eq : splitChild? row27658Orientation.signs box27658_2_gram63_run0 0 0 1 7 (-98478719165209) false = box27658_2_gram63_left := by decide +kernel

private def box27658_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram63_run0 0 0 1 7 (-98478719165209) true).map Grid.toRows)
private def box27658_2_gram63_right : Option (Grid 12) := box27658_2_gram63_rightRows.map Grid.ofRows
private theorem box27658_2_gram63_right_eq : splitChild? row27658Orientation.signs box27658_2_gram63_run0 0 0 1 7 (-98478719165209) true = box27658_2_gram63_right := by decide +kernel

private def box27658_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram63_left.bind (run row27658Orientation.signs 31 0x52bab2a6a296b6a5b284b5939253653242515341a950954065bab584b3849053a052b2818571847154714371827152715071407153414370327021707310))).map Grid.toRows)
private def box27658_2_gram64_run0 : Option (Grid 12) := box27658_2_gram64_run0Rows.map Grid.ofRows
private theorem box27658_2_gram64_run0_eq : (box27658_2_gram63_left.bind (run row27658Orientation.signs 31 0x52bab2a6a296b6a5b284b5939253653242515341a950954065bab584b3849053a052b2818571847154714371827152715071407153414370327021707310)) = box27658_2_gram64_run0 := by decide +kernel

private theorem box27658_2_gram64_run : box27658_2_gram63_left.bind (run row27658Orientation.signs 31 0x52bab2a6a296b6a5b284b5939253653242515341a950954065bab584b3849053a052b2818571847154714371827152715071407153414370327021707310) = box27658_2_gram64_run0 :=
  box27658_2_gram64_run0_eq

def box27658_2_gram64 : Tree 12 := .close 31 0x52bab2a6a296b6a5b284b5939253653242515341a950954065bab584b3849053a052b2818571847154714371827152715071407153414370327021707310
private theorem box27658_2_gram64_checked : box27658_2_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram64_run (by decide +kernel)

private def box27658_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram63_right.bind (run row27658Orientation.signs 32 0x108381b2b162b152b281b261b6218270b296b6a5b584b284b184b19385738273917381738073925365326132b2818571847154718271527142513270917021707310))).map Grid.toRows)
private def box27658_2_gram65_run0 : Option (Grid 12) := box27658_2_gram65_run0Rows.map Grid.ofRows
private theorem box27658_2_gram65_run0_eq : (box27658_2_gram63_right.bind (run row27658Orientation.signs 32 0x108381b2b162b152b281b261b6218270b296b6a5b584b284b184b19385738273917381738073925365326132b2818571847154718271527142513270917021707310)) = box27658_2_gram65_run0 := by decide +kernel

private def box27658_2_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram65_run0.bind (run row27658Orientation.signs 1 0x1083))).map Grid.toRows)
private def box27658_2_gram65_run32 : Option (Grid 12) := box27658_2_gram65_run32Rows.map Grid.ofRows
private theorem box27658_2_gram65_run32_eq : (box27658_2_gram65_run0.bind (run row27658Orientation.signs 1 0x1083)) = box27658_2_gram65_run32 := by decide +kernel

private theorem box27658_2_gram65_run : box27658_2_gram63_right.bind (run row27658Orientation.signs 33 0x108381b2b162b152b281b261b6218270b296b6a5b584b284b184b19385738273917381738073925365326132b2818571847154718271527142513270917021707310) = box27658_2_gram65_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x108381b2b162b152b281b261b6218270b296b6a5b584b284b184b19385738273917381738073925365326132b2818571847154718271527142513270917021707310 box27658_2_gram65_run0_eq (box27658_2_gram65_run32_eq)

def box27658_2_gram65 : Tree 12 := .close 33 0x108381b2b162b152b281b261b6218270b296b6a5b584b284b184b19385738273917381738073925365326132b2818571847154718271527142513270917021707310
private theorem box27658_2_gram65_checked : box27658_2_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram65_run (by decide +kernel)

def box27658_2_gram63 : Tree 12 := .split 19 0x9540b19350735341b2909740b5402130b384b084b08380734371807150714071927032707310 1 7 (-98478719165209) box27658_2_gram64 box27658_2_gram65
private theorem box27658_2_gram63_checked : box27658_2_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram63_run box27658_2_gram63_left_eq box27658_2_gram63_right_eq box27658_2_gram64_checked box27658_2_gram65_checked

def box27658_2_gram61 : Tree 12 := .split 10 0x85412130b3846152653254715071437032707310 0 7 (92592735928902) box27658_2_gram62 box27658_2_gram63
private theorem box27658_2_gram61_checked : box27658_2_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram61_run box27658_2_gram61_left_eq box27658_2_gram61_right_eq box27658_2_gram62_checked box27658_2_gram63_checked

private def box27658_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram60_right.bind (run row27658Orientation.signs 32 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b1846073925376326532b28150715321b690b2909270b170917097409540b0845074b083807360737653653254718271527142715071407142515321327021707310))).map Grid.toRows)
private def box27658_2_gram66_run0 : Option (Grid 12) := box27658_2_gram66_run0Rows.map Grid.ofRows
private theorem box27658_2_gram66_run0_eq : (box27658_2_gram60_right.bind (run row27658Orientation.signs 32 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b1846073925376326532b28150715321b690b2909270b170917097409540b0845074b083807360737653653254718271527142715071407142515321327021707310)) = box27658_2_gram66_run0 := by decide +kernel

private def box27658_2_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram66_run0.bind (run row27658Orientation.signs 30 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b184))).map Grid.toRows)
private def box27658_2_gram66_run32 : Option (Grid 12) := box27658_2_gram66_run32Rows.map Grid.ofRows
private theorem box27658_2_gram66_run32_eq : (box27658_2_gram66_run0.bind (run row27658Orientation.signs 30 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b184)) = box27658_2_gram66_run32 := by decide +kernel

private theorem box27658_2_gram66_run : box27658_2_gram60_right.bind (run row27658Orientation.signs 62 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b1846073925376326532b28150715321b690b2909270b170917097409540b0845074b083807360737653653254718271527142715071407142515321327021707310) = box27658_2_gram66_run32 :=
  run_from_eq row27658Orientation.signs 32 30 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b1846073925376326532b28150715321b690b2909270b170917097409540b0845074b083807360737653653254718271527142715071407142515321327021707310 box27658_2_gram66_run0_eq (box27658_2_gram66_run32_eq)

def box27658_2_gram66 : Tree 12 := .close 62 0xb182b152b2818261862186b9b5a6b296b6a59265b1526152b621b5219870954065bab296925361324051b621b690b540954061206197b296b284b1846073925376326532b28150715321b690b2909270b170917097409540b0845074b083807360737653653254718271527142715071407142515321327021707310
private theorem box27658_2_gram66_checked : box27658_2_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram66_run (by decide +kernel)

def box27658_2_gram60 : Tree 12 := .split 5 0x21309174327097407310 1 7 (-92963706549121) box27658_2_gram61 box27658_2_gram66
private theorem box27658_2_gram60_checked : box27658_2_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram60_run box27658_2_gram60_left_eq box27658_2_gram60_right_eq box27658_2_gram61_checked box27658_2_gram66_checked

private def box27658_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram59_right.bind (run row27658Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27658_2_gram67_run0 : Option (Grid 12) := box27658_2_gram67_run0Rows.map Grid.ofRows
private theorem box27658_2_gram67_run0_eq : (box27658_2_gram59_right.bind (run row27658Orientation.signs 1 0x4350)) = box27658_2_gram67_run0 := by decide +kernel

private theorem box27658_2_gram67_run : box27658_2_gram59_right.bind (run row27658Orientation.signs 1 0x4350) = box27658_2_gram67_run0 :=
  box27658_2_gram67_run0_eq

private def box27658_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram67_run0 0 0 1 7 (-92963706549121) false).map Grid.toRows)
private def box27658_2_gram67_left : Option (Grid 12) := box27658_2_gram67_leftRows.map Grid.ofRows
private theorem box27658_2_gram67_left_eq : splitChild? row27658Orientation.signs box27658_2_gram67_run0 0 0 1 7 (-92963706549121) false = box27658_2_gram67_left := by decide +kernel

private def box27658_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram67_run0 0 0 1 7 (-92963706549121) true).map Grid.toRows)
private def box27658_2_gram67_right : Option (Grid 12) := box27658_2_gram67_rightRows.map Grid.ofRows
private theorem box27658_2_gram67_right_eq : splitChild? row27658Orientation.signs box27658_2_gram67_run0 0 0 1 7 (-92963706549121) true = box27658_2_gram67_right := by decide +kernel

private def box27658_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram67_left.bind (run row27658Orientation.signs 10 0x8541534140319540547143718071507143707310))).map Grid.toRows)
private def box27658_2_gram68_run0 : Option (Grid 12) := box27658_2_gram68_run0Rows.map Grid.ofRows
private theorem box27658_2_gram68_run0_eq : (box27658_2_gram67_left.bind (run row27658Orientation.signs 10 0x8541534140319540547143718071507143707310)) = box27658_2_gram68_run0 := by decide +kernel

private theorem box27658_2_gram68_run : box27658_2_gram67_left.bind (run row27658Orientation.signs 10 0x8541534140319540547143718071507143707310) = box27658_2_gram68_run0 :=
  box27658_2_gram68_run0_eq

private def box27658_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram68_run0 0 0 0 7 (104414152237366) false).map Grid.toRows)
private def box27658_2_gram68_left : Option (Grid 12) := box27658_2_gram68_leftRows.map Grid.ofRows
private theorem box27658_2_gram68_left_eq : splitChild? row27658Orientation.signs box27658_2_gram68_run0 0 0 0 7 (104414152237366) false = box27658_2_gram68_left := by decide +kernel

private def box27658_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram68_run0 0 0 0 7 (104414152237366) true).map Grid.toRows)
private def box27658_2_gram68_right : Option (Grid 12) := box27658_2_gram68_rightRows.map Grid.ofRows
private theorem box27658_2_gram68_right_eq : splitChild? row27658Orientation.signs box27658_2_gram68_run0 0 0 0 7 (104414152237366) true = box27658_2_gram68_right := by decide +kernel

private def box27658_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram68_left.bind (run row27658Orientation.signs 9 0xb593974040319540b3849174437197407310))).map Grid.toRows)
private def box27658_2_gram69_run0 : Option (Grid 12) := box27658_2_gram69_run0Rows.map Grid.ofRows
private theorem box27658_2_gram69_run0_eq : (box27658_2_gram68_left.bind (run row27658Orientation.signs 9 0xb593974040319540b3849174437197407310)) = box27658_2_gram69_run0 := by decide +kernel

private theorem box27658_2_gram69_run : box27658_2_gram68_left.bind (run row27658Orientation.signs 9 0xb593974040319540b3849174437197407310) = box27658_2_gram69_run0 :=
  box27658_2_gram69_run0_eq

private def box27658_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram69_run0 0 0 1 7 (-98478719165209) false).map Grid.toRows)
private def box27658_2_gram69_left : Option (Grid 12) := box27658_2_gram69_leftRows.map Grid.ofRows
private theorem box27658_2_gram69_left_eq : splitChild? row27658Orientation.signs box27658_2_gram69_run0 0 0 1 7 (-98478719165209) false = box27658_2_gram69_left := by decide +kernel

private def box27658_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram69_run0 0 0 1 7 (-98478719165209) true).map Grid.toRows)
private def box27658_2_gram69_right : Option (Grid 12) := box27658_2_gram69_rightRows.map Grid.ofRows
private theorem box27658_2_gram69_right_eq : splitChild? row27658Orientation.signs box27658_2_gram69_run0 0 0 1 7 (-98478719165209) true = box27658_2_gram69_right := by decide +kernel

private def box27658_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram69_left.bind (run row27658Orientation.signs 30 0x63a5a375a763a753a351a3b9a9b6b6a5a165b593653261325341954065bab584b3845273617350739053763285718471547143715071327021707310))).map Grid.toRows)
private def box27658_2_gram70_run0 : Option (Grid 12) := box27658_2_gram70_run0Rows.map Grid.ofRows
private theorem box27658_2_gram70_run0_eq : (box27658_2_gram69_left.bind (run row27658Orientation.signs 30 0x63a5a375a763a753a351a3b9a9b6b6a5a165b593653261325341954065bab584b3845273617350739053763285718471547143715071327021707310)) = box27658_2_gram70_run0 := by decide +kernel

private theorem box27658_2_gram70_run : box27658_2_gram69_left.bind (run row27658Orientation.signs 30 0x63a5a375a763a753a351a3b9a9b6b6a5a165b593653261325341954065bab584b3845273617350739053763285718471547143715071327021707310) = box27658_2_gram70_run0 :=
  box27658_2_gram70_run0_eq

def box27658_2_gram70 : Tree 12 := .close 30 0x63a5a375a763a753a351a3b9a9b6b6a5a165b593653261325341954065bab584b3845273617350739053763285718471547143715071327021707310
private theorem box27658_2_gram70_checked : box27658_2_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram69_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram70_run (by decide +kernel)

private def box27658_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram69_right.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b671527153412170b740b5402130b184b084b193b08391736173807376328471547143715071407132707310))).map Grid.toRows)
private def box27658_2_gram71_run0 : Option (Grid 12) := box27658_2_gram71_run0Rows.map Grid.ofRows
private theorem box27658_2_gram71_run0_eq : (box27658_2_gram69_right.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b671527153412170b740b5402130b184b084b193b08391736173807376328471547143715071407132707310)) = box27658_2_gram71_run0 := by decide +kernel

private theorem box27658_2_gram71_run : box27658_2_gram69_right.bind (run row27658Orientation.signs 26 0x65bab5a6b6a56532b671527153412170b740b5402130b184b084b193b08391736173807376328471547143715071407132707310) = box27658_2_gram71_run0 :=
  box27658_2_gram71_run0_eq

def box27658_2_gram71 : Tree 12 := .close 26 0x65bab5a6b6a56532b671527153412170b740b5402130b184b084b193b08391736173807376328471547143715071407132707310
private theorem box27658_2_gram71_checked : box27658_2_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram69_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram71_run (by decide +kernel)

def box27658_2_gram69 : Tree 12 := .split 9 0xb593974040319540b3849174437197407310 1 7 (-98478719165209) box27658_2_gram70 box27658_2_gram71
private theorem box27658_2_gram69_checked : box27658_2_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram68_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram69_run box27658_2_gram69_left_eq box27658_2_gram69_right_eq box27658_2_gram70_checked box27658_2_gram71_checked

private def box27658_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram68_right.bind (run row27658Orientation.signs 22 0x52a6a253a3b9a9b6b6a5b5936532a351954065bab5935273905353419540b384507390534371507132707310))).map Grid.toRows)
private def box27658_2_gram72_run0 : Option (Grid 12) := box27658_2_gram72_run0Rows.map Grid.ofRows
private theorem box27658_2_gram72_run0_eq : (box27658_2_gram68_right.bind (run row27658Orientation.signs 22 0x52a6a253a3b9a9b6b6a5b5936532a351954065bab5935273905353419540b384507390534371507132707310)) = box27658_2_gram72_run0 := by decide +kernel

private theorem box27658_2_gram72_run : box27658_2_gram68_right.bind (run row27658Orientation.signs 22 0x52a6a253a3b9a9b6b6a5b5936532a351954065bab5935273905353419540b384507390534371507132707310) = box27658_2_gram72_run0 :=
  box27658_2_gram72_run0_eq

def box27658_2_gram72 : Tree 12 := .close 22 0x52a6a253a3b9a9b6b6a5b5936532a351954065bab5935273905353419540b384507390534371507132707310
private theorem box27658_2_gram72_checked : box27658_2_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram72_run (by decide +kernel)

def box27658_2_gram68 : Tree 12 := .split 10 0x8541534140319540547143718071507143707310 0 7 (104414152237366) box27658_2_gram69 box27658_2_gram72
private theorem box27658_2_gram68_checked : box27658_2_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram67_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram68_run box27658_2_gram68_left_eq box27658_2_gram68_right_eq box27658_2_gram69_checked box27658_2_gram72_checked

private def box27658_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram67_right.bind (run row27658Orientation.signs 12 0xb38421744270425340714031435054714371507132707310))).map Grid.toRows)
private def box27658_2_gram73_run0 : Option (Grid 12) := box27658_2_gram73_run0Rows.map Grid.ofRows
private theorem box27658_2_gram73_run0_eq : (box27658_2_gram67_right.bind (run row27658Orientation.signs 12 0xb38421744270425340714031435054714371507132707310)) = box27658_2_gram73_run0 := by decide +kernel

private theorem box27658_2_gram73_run : box27658_2_gram67_right.bind (run row27658Orientation.signs 12 0xb38421744270425340714031435054714371507132707310) = box27658_2_gram73_run0 :=
  box27658_2_gram73_run0_eq

private def box27658_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram73_run0 0 0 0 7 (104414152237366) false).map Grid.toRows)
private def box27658_2_gram73_left : Option (Grid 12) := box27658_2_gram73_leftRows.map Grid.ofRows
private theorem box27658_2_gram73_left_eq : splitChild? row27658Orientation.signs box27658_2_gram73_run0 0 0 0 7 (104414152237366) false = box27658_2_gram73_left := by decide +kernel

private def box27658_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram73_run0 0 0 0 7 (104414152237366) true).map Grid.toRows)
private def box27658_2_gram73_right : Option (Grid 12) := box27658_2_gram73_rightRows.map Grid.ofRows
private theorem box27658_2_gram73_right_eq : splitChild? row27658Orientation.signs box27658_2_gram73_run0 0 0 0 7 (104414152237366) true = box27658_2_gram73_right := by decide +kernel

private def box27658_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram73_left.bind (run row27658Orientation.signs 32 0xb2a5a265b2845263635265bab673b2815321b2909270b150b7409740b540b384b084b08380738072763265324371827152714271407153214270327021707310))).map Grid.toRows)
private def box27658_2_gram74_run0 : Option (Grid 12) := box27658_2_gram74_run0Rows.map Grid.ofRows
private theorem box27658_2_gram74_run0_eq : (box27658_2_gram73_left.bind (run row27658Orientation.signs 32 0xb2a5a265b2845263635265bab673b2815321b2909270b150b7409740b540b384b084b08380738072763265324371827152714271407153214270327021707310)) = box27658_2_gram74_run0 := by decide +kernel

private theorem box27658_2_gram74_run : box27658_2_gram73_left.bind (run row27658Orientation.signs 32 0xb2a5a265b2845263635265bab673b2815321b2909270b150b7409740b540b384b084b08380738072763265324371827152714271407153214270327021707310) = box27658_2_gram74_run0 :=
  box27658_2_gram74_run0_eq

def box27658_2_gram74 : Tree 12 := .close 32 0xb2a5a265b2845263635265bab673b2815321b2909270b150b7409740b540b384b084b08380738072763265324371827152714271407153214270327021707310
private theorem box27658_2_gram74_checked : box27658_2_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram74_run (by decide +kernel)

private def box27658_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram73_right.bind (run row27658Orientation.signs 25 0x613282715271987021709740b5402130b384b0849174b0838073867260726152763265324371807150714071327097407310))).map Grid.toRows)
private def box27658_2_gram75_run0 : Option (Grid 12) := box27658_2_gram75_run0Rows.map Grid.ofRows
private theorem box27658_2_gram75_run0_eq : (box27658_2_gram73_right.bind (run row27658Orientation.signs 25 0x613282715271987021709740b5402130b384b0849174b0838073867260726152763265324371807150714071327097407310)) = box27658_2_gram75_run0 := by decide +kernel

private theorem box27658_2_gram75_run : box27658_2_gram73_right.bind (run row27658Orientation.signs 25 0x613282715271987021709740b5402130b384b0849174b0838073867260726152763265324371807150714071327097407310) = box27658_2_gram75_run0 :=
  box27658_2_gram75_run0_eq

private def box27658_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram75_run0 0 0 1 7 (-87448693933033) false).map Grid.toRows)
private def box27658_2_gram75_left : Option (Grid 12) := box27658_2_gram75_leftRows.map Grid.ofRows
private theorem box27658_2_gram75_left_eq : splitChild? row27658Orientation.signs box27658_2_gram75_run0 0 0 1 7 (-87448693933033) false = box27658_2_gram75_left := by decide +kernel

private def box27658_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram75_run0 0 0 1 7 (-87448693933033) true).map Grid.toRows)
private def box27658_2_gram75_right : Option (Grid 12) := box27658_2_gram75_rightRows.map Grid.ofRows
private theorem box27658_2_gram75_right_eq : splitChild? row27658Orientation.signs box27658_2_gram75_run0 0 0 1 7 (-87448693933033) true = box27658_2_gram75_right := by decide +kernel

private def box27658_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram75_left.bind (run row27658Orientation.signs 22 0x65ba6532b6715341b740b540b184b084b1939173807376326132847154714371527180715071327021707310))).map Grid.toRows)
private def box27658_2_gram76_run0 : Option (Grid 12) := box27658_2_gram76_run0Rows.map Grid.ofRows
private theorem box27658_2_gram76_run0_eq : (box27658_2_gram75_left.bind (run row27658Orientation.signs 22 0x65ba6532b6715341b740b540b184b084b1939173807376326132847154714371527180715071327021707310)) = box27658_2_gram76_run0 := by decide +kernel

private theorem box27658_2_gram76_run : box27658_2_gram75_left.bind (run row27658Orientation.signs 22 0x65ba6532b6715341b740b540b184b084b1939173807376326132847154714371527180715071327021707310) = box27658_2_gram76_run0 :=
  box27658_2_gram76_run0_eq

def box27658_2_gram76 : Tree 12 := .close 22 0x65ba6532b6715341b740b540b184b084b1939173807376326132847154714371527180715071327021707310
private theorem box27658_2_gram76_checked : box27658_2_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram76_run (by decide +kernel)

private def box27658_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram75_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b1846532813284715341b6708270b170b740b54065ba86b9b6a5b0848673657380736073b643763265328132613284716471547143718271527150714071862153215021327021707310))).map Grid.toRows)
private def box27658_2_gram77_run0 : Option (Grid 12) := box27658_2_gram77_run0Rows.map Grid.ofRows
private theorem box27658_2_gram77_run0_eq : (box27658_2_gram75_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b1846532813284715341b6708270b170b740b54065ba86b9b6a5b0848673657380736073b643763265328132613284716471547143718271527150714071862153215021327021707310)) = box27658_2_gram77_run0 := by decide +kernel

private def box27658_2_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram77_run0.bind (run row27658Orientation.signs 8 0xb186b176b6a5b1846532813284715341))).map Grid.toRows)
private def box27658_2_gram77_run32 : Option (Grid 12) := box27658_2_gram77_run32Rows.map Grid.ofRows
private theorem box27658_2_gram77_run32_eq : (box27658_2_gram77_run0.bind (run row27658Orientation.signs 8 0xb186b176b6a5b1846532813284715341)) = box27658_2_gram77_run32 := by decide +kernel

private theorem box27658_2_gram77_run : box27658_2_gram75_right.bind (run row27658Orientation.signs 40 0xb186b176b6a5b1846532813284715341b6708270b170b740b54065ba86b9b6a5b0848673657380736073b643763265328132613284716471547143718271527150714071862153215021327021707310) = box27658_2_gram77_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb186b176b6a5b1846532813284715341b6708270b170b740b54065ba86b9b6a5b0848673657380736073b643763265328132613284716471547143718271527150714071862153215021327021707310 box27658_2_gram77_run0_eq (box27658_2_gram77_run32_eq)

def box27658_2_gram77 : Tree 12 := .close 40 0xb186b176b6a5b1846532813284715341b6708270b170b740b54065ba86b9b6a5b0848673657380736073b643763265328132613284716471547143718271527150714071862153215021327021707310
private theorem box27658_2_gram77_checked : box27658_2_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram75_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram77_run (by decide +kernel)

def box27658_2_gram75 : Tree 12 := .split 25 0x613282715271987021709740b5402130b384b0849174b0838073867260726152763265324371807150714071327097407310 1 7 (-87448693933033) box27658_2_gram76 box27658_2_gram77
private theorem box27658_2_gram75_checked : box27658_2_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram75_run box27658_2_gram75_left_eq box27658_2_gram75_right_eq box27658_2_gram76_checked box27658_2_gram77_checked

def box27658_2_gram73 : Tree 12 := .split 12 0xb38421744270425340714031435054714371507132707310 0 7 (104414152237366) box27658_2_gram74 box27658_2_gram75
private theorem box27658_2_gram73_checked : box27658_2_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram67_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram73_run box27658_2_gram73_left_eq box27658_2_gram73_right_eq box27658_2_gram74_checked box27658_2_gram75_checked

def box27658_2_gram67 : Tree 12 := .split 1 0x4350 1 7 (-92963706549121) box27658_2_gram68 box27658_2_gram73
private theorem box27658_2_gram67_checked : box27658_2_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram67_run box27658_2_gram67_left_eq box27658_2_gram67_right_eq box27658_2_gram68_checked box27658_2_gram73_checked

def box27658_2_gram59 : Tree 12 := .split 5 0x97539540547180715071 0 7 (98503444083134) box27658_2_gram60 box27658_2_gram67
private theorem box27658_2_gram59_checked : box27658_2_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram58_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram59_run box27658_2_gram59_left_eq box27658_2_gram59_right_eq box27658_2_gram60_checked box27658_2_gram67_checked

private def box27658_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram58_right.bind (run row27658Orientation.signs 8 0x42512130917454713270974097307310))).map Grid.toRows)
private def box27658_2_gram78_run0 : Option (Grid 12) := box27658_2_gram78_run0Rows.map Grid.ofRows
private theorem box27658_2_gram78_run0_eq : (box27658_2_gram58_right.bind (run row27658Orientation.signs 8 0x42512130917454713270974097307310)) = box27658_2_gram78_run0 := by decide +kernel

private theorem box27658_2_gram78_run : box27658_2_gram58_right.bind (run row27658Orientation.signs 8 0x42512130917454713270974097307310) = box27658_2_gram78_run0 :=
  box27658_2_gram78_run0_eq

private def box27658_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram78_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27658_2_gram78_left : Option (Grid 12) := box27658_2_gram78_leftRows.map Grid.ofRows
private theorem box27658_2_gram78_left_eq : splitChild? row27658Orientation.signs box27658_2_gram78_run0 0 0 0 7 (98503444083134) false = box27658_2_gram78_left := by decide +kernel

private def box27658_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram78_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27658_2_gram78_right : Option (Grid 12) := box27658_2_gram78_rightRows.map Grid.ofRows
private theorem box27658_2_gram78_right_eq : splitChild? row27658Orientation.signs box27658_2_gram78_run0 0 0 0 7 (98503444083134) true = box27658_2_gram78_right := by decide +kernel

private def box27658_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram78_left.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b621b296b621b1706197b097b296b284b0848073613291709840974073203210619740515021b690439092704270974060737632b28182715071b290b14021303210b0845074b0838073765340719231532192703270917021707310))).map Grid.toRows)
private def box27658_2_gram79_run0 : Option (Grid 12) := box27658_2_gram79_run0Rows.map Grid.ofRows
private theorem box27658_2_gram79_run0_eq : (box27658_2_gram78_left.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b621b296b621b1706197b097b296b284b0848073613291709840974073203210619740515021b690439092704270974060737632b28182715071b290b14021303210b0845074b0838073765340719231532192703270917021707310)) = box27658_2_gram79_run0 := by decide +kernel

private def box27658_2_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram79_run0.bind (run row27658Orientation.signs 18 0x86b9b296b621b296b621b296b621b1706197b097b296b284b08480736132917098409740))).map Grid.toRows)
private def box27658_2_gram79_run32 : Option (Grid 12) := box27658_2_gram79_run32Rows.map Grid.ofRows
private theorem box27658_2_gram79_run32_eq : (box27658_2_gram79_run0.bind (run row27658Orientation.signs 18 0x86b9b296b621b296b621b296b621b1706197b097b296b284b08480736132917098409740)) = box27658_2_gram79_run32 := by decide +kernel

private theorem box27658_2_gram79_run : box27658_2_gram78_left.bind (run row27658Orientation.signs 50 0x86b9b296b621b296b621b296b621b1706197b097b296b284b0848073613291709840974073203210619740515021b690439092704270974060737632b28182715071b290b14021303210b0845074b0838073765340719231532192703270917021707310) = box27658_2_gram79_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x86b9b296b621b296b621b296b621b1706197b097b296b284b0848073613291709840974073203210619740515021b690439092704270974060737632b28182715071b290b14021303210b0845074b0838073765340719231532192703270917021707310 box27658_2_gram79_run0_eq (box27658_2_gram79_run32_eq)

private def box27658_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram79_run32 0 0 1 7 (-70903656084769) false).map Grid.toRows)
private def box27658_2_gram79_left : Option (Grid 12) := box27658_2_gram79_leftRows.map Grid.ofRows
private theorem box27658_2_gram79_left_eq : splitChild? row27658Orientation.signs box27658_2_gram79_run32 0 0 1 7 (-70903656084769) false = box27658_2_gram79_left := by decide +kernel

private def box27658_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram79_run32 0 0 1 7 (-70903656084769) true).map Grid.toRows)
private def box27658_2_gram79_right : Option (Grid 12) := box27658_2_gram79_rightRows.map Grid.ofRows
private theorem box27658_2_gram79_right_eq : splitChild? row27658Orientation.signs box27658_2_gram79_run32 0 0 1 7 (-70903656084769) true = box27658_2_gram79_right := by decide +kernel

private def box27658_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram79_left.bind (run row27658Orientation.signs 32 0x653252715321213065ba32b8b397b387b5a6b796b296925365328271b6217621b5215321b74097409540321065ba6197b296b284b184b15281325471827152714271507140719231b6217621b17091702170b5407310))).map Grid.toRows)
private def box27658_2_gram80_run0 : Option (Grid 12) := box27658_2_gram80_run0Rows.map Grid.ofRows
private theorem box27658_2_gram80_run0_eq : (box27658_2_gram79_left.bind (run row27658Orientation.signs 32 0x653252715321213065ba32b8b397b387b5a6b796b296925365328271b6217621b5215321b74097409540321065ba6197b296b284b184b15281325471827152714271507140719231b6217621b17091702170b5407310)) = box27658_2_gram80_run0 := by decide +kernel

private def box27658_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram80_run0.bind (run row27658Orientation.signs 11 0x653252715321213065ba32b8b397b387b5a6b796b296))).map Grid.toRows)
private def box27658_2_gram80_run32 : Option (Grid 12) := box27658_2_gram80_run32Rows.map Grid.ofRows
private theorem box27658_2_gram80_run32_eq : (box27658_2_gram80_run0.bind (run row27658Orientation.signs 11 0x653252715321213065ba32b8b397b387b5a6b796b296)) = box27658_2_gram80_run32 := by decide +kernel

private theorem box27658_2_gram80_run : box27658_2_gram79_left.bind (run row27658Orientation.signs 43 0x653252715321213065ba32b8b397b387b5a6b796b296925365328271b6217621b5215321b74097409540321065ba6197b296b284b184b15281325471827152714271507140719231b6217621b17091702170b5407310) = box27658_2_gram80_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x653252715321213065ba32b8b397b387b5a6b796b296925365328271b6217621b5215321b74097409540321065ba6197b296b284b184b15281325471827152714271507140719231b6217621b17091702170b5407310 box27658_2_gram80_run0_eq (box27658_2_gram80_run32_eq)

def box27658_2_gram80 : Tree 12 := .close 43 0x653252715321213065ba32b8b397b387b5a6b796b296925365328271b6217621b5215321b74097409540321065ba6197b296b284b184b15281325471827152714271507140719231b6217621b17091702170b5407310
private theorem box27658_2_gram80_checked : box27658_2_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram80_run (by decide +kernel)

private def box27658_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram79_right.bind (run row27658Orientation.signs 15 0x32b8b397b796b296b3847683928343718271b62186217621327021707310))).map Grid.toRows)
private def box27658_2_gram81_run0 : Option (Grid 12) := box27658_2_gram81_run0Rows.map Grid.ofRows
private theorem box27658_2_gram81_run0_eq : (box27658_2_gram79_right.bind (run row27658Orientation.signs 15 0x32b8b397b796b296b3847683928343718271b62186217621327021707310)) = box27658_2_gram81_run0 := by decide +kernel

private theorem box27658_2_gram81_run : box27658_2_gram79_right.bind (run row27658Orientation.signs 15 0x32b8b397b796b296b3847683928343718271b62186217621327021707310) = box27658_2_gram81_run0 :=
  box27658_2_gram81_run0_eq

def box27658_2_gram81 : Tree 12 := .close 15 0x32b8b397b796b296b3847683928343718271b62186217621327021707310
private theorem box27658_2_gram81_checked : box27658_2_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram81_run (by decide +kernel)

def box27658_2_gram79 : Tree 12 := .split 50 0x86b9b296b621b296b621b296b621b1706197b097b296b284b0848073613291709840974073203210619740515021b690439092704270974060737632b28182715071b290b14021303210b0845074b0838073765340719231532192703270917021707310 1 7 (-70903656084769) box27658_2_gram80 box27658_2_gram81
private theorem box27658_2_gram79_checked : box27658_2_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram78_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram79_run box27658_2_gram79_left_eq box27658_2_gram79_right_eq box27658_2_gram80_checked box27658_2_gram81_checked

private def box27658_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram78_right.bind (run row27658Orientation.signs 17 0x6132b281b29092704270b17097403210b084b0838073765380728271407121707310))).map Grid.toRows)
private def box27658_2_gram82_run0 : Option (Grid 12) := box27658_2_gram82_run0Rows.map Grid.ofRows
private theorem box27658_2_gram82_run0_eq : (box27658_2_gram78_right.bind (run row27658Orientation.signs 17 0x6132b281b29092704270b17097403210b084b0838073765380728271407121707310)) = box27658_2_gram82_run0 := by decide +kernel

private theorem box27658_2_gram82_run : box27658_2_gram78_right.bind (run row27658Orientation.signs 17 0x6132b281b29092704270b17097403210b084b0838073765380728271407121707310) = box27658_2_gram82_run0 :=
  box27658_2_gram82_run0_eq

private def box27658_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram82_run0 0 0 1 7 (-70903656084769) false).map Grid.toRows)
private def box27658_2_gram82_left : Option (Grid 12) := box27658_2_gram82_leftRows.map Grid.ofRows
private theorem box27658_2_gram82_left_eq : splitChild? row27658Orientation.signs box27658_2_gram82_run0 0 0 1 7 (-70903656084769) false = box27658_2_gram82_left := by decide +kernel

private def box27658_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram82_run0 0 0 1 7 (-70903656084769) true).map Grid.toRows)
private def box27658_2_gram82_right : Option (Grid 12) := box27658_2_gram82_rightRows.map Grid.ofRows
private theorem box27658_2_gram82_right_eq : splitChild? row27658Orientation.signs box27658_2_gram82_run0 0 0 1 7 (-70903656084769) true = box27658_2_gram82_right := by decide +kernel

private def box27658_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram82_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a1656152b621b52165bab296b6216197b296b18491749253653261325321b690b1709740b54095406197b284b0848073607376325471827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_2_gram83_run0 : Option (Grid 12) := box27658_2_gram83_run0Rows.map Grid.ofRows
private theorem box27658_2_gram83_run0_eq : (box27658_2_gram82_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a1656152b621b52165bab296b6216197b296b18491749253653261325321b690b1709740b54095406197b284b0848073607376325471827152714271807150714071327021707310)) = box27658_2_gram83_run0 := by decide +kernel

private def box27658_2_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram83_run0.bind (run row27658Orientation.signs 9 0x21b8b1a6b296b6a59265a1656152b621b521))).map Grid.toRows)
private def box27658_2_gram83_run32 : Option (Grid 12) := box27658_2_gram83_run32Rows.map Grid.ofRows
private theorem box27658_2_gram83_run32_eq : (box27658_2_gram83_run0.bind (run row27658Orientation.signs 9 0x21b8b1a6b296b6a59265a1656152b621b521)) = box27658_2_gram83_run32 := by decide +kernel

private theorem box27658_2_gram83_run : box27658_2_gram82_left.bind (run row27658Orientation.signs 41 0x21b8b1a6b296b6a59265a1656152b621b52165bab296b6216197b296b18491749253653261325321b690b1709740b54095406197b284b0848073607376325471827152714271807150714071327021707310) = box27658_2_gram83_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x21b8b1a6b296b6a59265a1656152b621b52165bab296b6216197b296b18491749253653261325321b690b1709740b54095406197b284b0848073607376325471827152714271807150714071327021707310 box27658_2_gram83_run0_eq (box27658_2_gram83_run32_eq)

def box27658_2_gram83 : Tree 12 := .close 41 0x21b8b1a6b296b6a59265a1656152b621b52165bab296b6216197b296b18491749253653261325321b690b1709740b54095406197b284b0848073607376325471827152714271807150714071327021707310
private theorem box27658_2_gram83_checked : box27658_2_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram83_run (by decide +kernel)

private def box27658_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram82_right.bind (run row27658Orientation.signs 32 0x21b6b284b182618261528271b621862165ba86b9b296b18481326132b621b690b1709840b54032106197b296b094b284b084507480736073b643763243718271427150714071923176213270917021707310))).map Grid.toRows)
private def box27658_2_gram84_run0 : Option (Grid 12) := box27658_2_gram84_run0Rows.map Grid.ofRows
private theorem box27658_2_gram84_run0_eq : (box27658_2_gram82_right.bind (run row27658Orientation.signs 32 0x21b6b284b182618261528271b621862165ba86b9b296b18481326132b621b690b1709840b54032106197b296b094b284b084507480736073b643763243718271427150714071923176213270917021707310)) = box27658_2_gram84_run0 := by decide +kernel

private def box27658_2_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram84_run0.bind (run row27658Orientation.signs 9 0x21b6b284b182618261528271b621862165ba))).map Grid.toRows)
private def box27658_2_gram84_run32 : Option (Grid 12) := box27658_2_gram84_run32Rows.map Grid.ofRows
private theorem box27658_2_gram84_run32_eq : (box27658_2_gram84_run0.bind (run row27658Orientation.signs 9 0x21b6b284b182618261528271b621862165ba)) = box27658_2_gram84_run32 := by decide +kernel

private theorem box27658_2_gram84_run : box27658_2_gram82_right.bind (run row27658Orientation.signs 41 0x21b6b284b182618261528271b621862165ba86b9b296b18481326132b621b690b1709840b54032106197b296b094b284b084507480736073b643763243718271427150714071923176213270917021707310) = box27658_2_gram84_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x21b6b284b182618261528271b621862165ba86b9b296b18481326132b621b690b1709840b54032106197b296b094b284b084507480736073b643763243718271427150714071923176213270917021707310 box27658_2_gram84_run0_eq (box27658_2_gram84_run32_eq)

def box27658_2_gram84 : Tree 12 := .close 41 0x21b6b284b182618261528271b621862165ba86b9b296b18481326132b621b690b1709840b54032106197b296b094b284b084507480736073b643763243718271427150714071923176213270917021707310
private theorem box27658_2_gram84_checked : box27658_2_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram84_run (by decide +kernel)

def box27658_2_gram82 : Tree 12 := .split 17 0x6132b281b29092704270b17097403210b084b0838073765380728271407121707310 1 7 (-70903656084769) box27658_2_gram83 box27658_2_gram84
private theorem box27658_2_gram82_checked : box27658_2_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram78_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram82_run box27658_2_gram82_left_eq box27658_2_gram82_right_eq box27658_2_gram83_checked box27658_2_gram84_checked

def box27658_2_gram78 : Tree 12 := .split 8 0x42512130917454713270974097307310 0 7 (98503444083134) box27658_2_gram79 box27658_2_gram82
private theorem box27658_2_gram78_checked : box27658_2_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram58_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram78_run box27658_2_gram78_left_eq box27658_2_gram78_right_eq box27658_2_gram79_checked box27658_2_gram82_checked

def box27658_2_gram58 : Tree 12 := .split 0 0x0 1 7 (-81933681316945) box27658_2_gram59 box27658_2_gram78
theorem box27658_2_gram58_checked : box27658_2_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram58_run box27658_2_gram58_left_eq box27658_2_gram58_right_eq box27658_2_gram59_checked box27658_2_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
