module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_7_gram102_run : box27658_7_gram96_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram96_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram96_right

private def box27658_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram96_right 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27658_7_gram102_left : Option (Grid 12) := box27658_7_gram102_leftRows.map Grid.ofRows
private theorem box27658_7_gram102_left_eq : splitChild? row27658Orientation.signs box27658_7_gram96_right 0 0 1 7 (-79145591760654) false = box27658_7_gram102_left := by decide +kernel

private def box27658_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram96_right 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27658_7_gram102_right : Option (Grid 12) := box27658_7_gram102_rightRows.map Grid.ofRows
private theorem box27658_7_gram102_right_eq : splitChild? row27658Orientation.signs box27658_7_gram96_right 0 0 1 7 (-79145591760654) true = box27658_7_gram102_right := by decide +kernel

private def box27658_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram102_left.bind (run row27658Orientation.signs 4 0x9753954054718071))).map Grid.toRows)
private def box27658_7_gram103_run0 : Option (Grid 12) := box27658_7_gram103_run0Rows.map Grid.ofRows
private theorem box27658_7_gram103_run0_eq : (box27658_7_gram102_left.bind (run row27658Orientation.signs 4 0x9753954054718071)) = box27658_7_gram103_run0 := by decide +kernel

private theorem box27658_7_gram103_run : box27658_7_gram102_left.bind (run row27658Orientation.signs 4 0x9753954054718071) = box27658_7_gram103_run0 :=
  box27658_7_gram103_run0_eq

private def box27658_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram103_run0 0 0 0 7 (101683074193722) false).map Grid.toRows)
private def box27658_7_gram103_left : Option (Grid 12) := box27658_7_gram103_leftRows.map Grid.ofRows
private theorem box27658_7_gram103_left_eq : splitChild? row27658Orientation.signs box27658_7_gram103_run0 0 0 0 7 (101683074193722) false = box27658_7_gram103_left := by decide +kernel

private def box27658_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram103_run0 0 0 0 7 (101683074193722) true).map Grid.toRows)
private def box27658_7_gram103_right : Option (Grid 12) := box27658_7_gram103_rightRows.map Grid.ofRows
private theorem box27658_7_gram103_right_eq : splitChild? row27658Orientation.signs box27658_7_gram103_run0 0 0 0 7 (101683074193722) true = box27658_7_gram103_right := by decide +kernel

private def box27658_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram103_left.bind (run row27658Orientation.signs 15 0xb2909270b17097402130b0845074b0838073765342534371407132707310))).map Grid.toRows)
private def box27658_7_gram104_run0 : Option (Grid 12) := box27658_7_gram104_run0Rows.map Grid.ofRows
private theorem box27658_7_gram104_run0_eq : (box27658_7_gram103_left.bind (run row27658Orientation.signs 15 0xb2909270b17097402130b0845074b0838073765342534371407132707310)) = box27658_7_gram104_run0 := by decide +kernel

private theorem box27658_7_gram104_run : box27658_7_gram103_left.bind (run row27658Orientation.signs 15 0xb2909270b17097402130b0845074b0838073765342534371407132707310) = box27658_7_gram104_run0 :=
  box27658_7_gram104_run0_eq

private def box27658_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram104_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27658_7_gram104_left : Option (Grid 12) := box27658_7_gram104_leftRows.map Grid.ofRows
private theorem box27658_7_gram104_left_eq : splitChild? row27658Orientation.signs box27658_7_gram104_run0 0 0 1 7 (-84945490789442) false = box27658_7_gram104_left := by decide +kernel

private def box27658_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram104_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27658_7_gram104_right : Option (Grid 12) := box27658_7_gram104_rightRows.map Grid.ofRows
private theorem box27658_7_gram104_right_eq : splitChild? row27658Orientation.signs box27658_7_gram104_run0 0 0 1 7 (-84945490789442) true = box27658_7_gram104_right := by decide +kernel

private def box27658_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram104_left.bind (run row27658Orientation.signs 32 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b184917492539053653261325341b690b1704350974095406094b284b08480736073615276326532b2818471547143718271527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_7_gram105_run0 : Option (Grid 12) := box27658_7_gram105_run0Rows.map Grid.ofRows
private theorem box27658_7_gram105_run0_eq : (box27658_7_gram104_left.bind (run row27658Orientation.signs 32 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b184917492539053653261325341b690b1704350974095406094b284b08480736073615276326532b2818471547143718271527142718071507140715321327021707310)) = box27658_7_gram105_run0 := by decide +kernel

private def box27658_7_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram105_run0.bind (run row27658Orientation.signs 32 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b1849174))).map Grid.toRows)
private def box27658_7_gram105_run32 : Option (Grid 12) := box27658_7_gram105_run32Rows.map Grid.ofRows
private theorem box27658_7_gram105_run32_eq : (box27658_7_gram105_run0.bind (run row27658Orientation.signs 32 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b1849174)) = box27658_7_gram105_run32 := by decide +kernel

private def box27658_7_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram105_run32.bind (run row27658Orientation.signs 8 0x9562527152619540213065bab5a6b6a5))).map Grid.toRows)
private def box27658_7_gram105_run64 : Option (Grid 12) := box27658_7_gram105_run64Rows.map Grid.ofRows
private theorem box27658_7_gram105_run64_eq : (box27658_7_gram105_run32.bind (run row27658Orientation.signs 8 0x9562527152619540213065bab5a6b6a5)) = box27658_7_gram105_run64 := by decide +kernel

private theorem box27658_7_gram105_run : box27658_7_gram104_left.bind (run row27658Orientation.signs 72 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b184917492539053653261325341b690b1704350974095406094b284b08480736073615276326532b2818471547143718271527142718071507140715321327021707310) = box27658_7_gram105_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b184917492539053653261325341b690b1704350974095406094b284b08480736073615276326532b2818471547143718271527142718071507140715321327021707310 box27658_7_gram105_run0_eq (run_from_eq row27658Orientation.signs 32 8 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b1849174 box27658_7_gram105_run32_eq (box27658_7_gram105_run64_eq))

def box27658_7_gram105 : Tree 12 := .close 72 0x9562527152619540213065bab5a6b6a532959265b593925390539562b3526152b62165bab29692656152b62192709740954065ba6197b296917492539053b621b6909740b54095406197b296b184917492539053653261325341b690b1704350974095406094b284b08480736073615276326532b2818471547143718271527142718071507140715321327021707310
private theorem box27658_7_gram105_checked : box27658_7_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram105_run (by decide +kernel)

private def box27658_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram104_right.bind (run row27658Orientation.signs 32 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b621762198709840974095406197b296b284b1849174925390536132b6908270b170b7409740b540954061205310b084807360737632b2818471547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_7_gram106_run0 : Option (Grid 12) := box27658_7_gram106_run0Rows.map Grid.ofRows
private theorem box27658_7_gram106_run0_eq : (box27658_7_gram104_right.bind (run row27658Orientation.signs 32 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b621762198709840974095406197b296b284b1849174925390536132b6908270b170b7409740b540954061205310b084807360737632b2818471547182715271427150714071327021707310)) = box27658_7_gram106_run0 := by decide +kernel

private def box27658_7_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram106_run0.bind (run row27658Orientation.signs 29 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b62176219870984097409540))).map Grid.toRows)
private def box27658_7_gram106_run32 : Option (Grid 12) := box27658_7_gram106_run32Rows.map Grid.ofRows
private theorem box27658_7_gram106_run32_eq : (box27658_7_gram106_run0.bind (run row27658Orientation.signs 29 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b62176219870984097409540)) = box27658_7_gram106_run32 := by decide +kernel

private theorem box27658_7_gram106_run : box27658_7_gram104_right.bind (run row27658Orientation.signs 61 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b621762198709840974095406197b296b284b1849174925390536132b6908270b170b7409740b540954061205310b084807360737632b2818471547182715271427150714071327021707310) = box27658_7_gram106_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b621762198709840974095406197b296b284b1849174925390536132b6908270b170b7409740b540954061205310b084807360737632b2818471547182715271427150714071327021707310 box27658_7_gram106_run0_eq (box27658_7_gram106_run32_eq)

def box27658_7_gram106 : Tree 12 := .close 61 0xb182b17282b1b781b2818271b2969265b1848163925395626352b1526152862165ba86b96197b296917481939253b621762198709840974095406197b296b284b1849174925390536132b6908270b170b7409740b540954061205310b084807360737632b2818471547182715271427150714071327021707310
private theorem box27658_7_gram106_checked : box27658_7_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram106_run (by decide +kernel)

def box27658_7_gram104 : Tree 12 := .split 15 0xb2909270b17097402130b0845074b0838073765342534371407132707310 1 7 (-84945490789442) box27658_7_gram105 box27658_7_gram106
private theorem box27658_7_gram104_checked : box27658_7_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram103_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram104_run box27658_7_gram104_left_eq box27658_7_gram104_right_eq box27658_7_gram105_checked box27658_7_gram106_checked

private def box27658_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram103_right.bind (run row27658Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27658_7_gram107_run0 : Option (Grid 12) := box27658_7_gram107_run0Rows.map Grid.ofRows
private theorem box27658_7_gram107_run0_eq : (box27658_7_gram103_right.bind (run row27658Orientation.signs 3 0xb38443505071)) = box27658_7_gram107_run0 := by decide +kernel

private theorem box27658_7_gram107_run : box27658_7_gram103_right.bind (run row27658Orientation.signs 3 0xb38443505071) = box27658_7_gram107_run0 :=
  box27658_7_gram107_run0_eq

private def box27658_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram107_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27658_7_gram107_left : Option (Grid 12) := box27658_7_gram107_leftRows.map Grid.ofRows
private theorem box27658_7_gram107_left_eq : splitChild? row27658Orientation.signs box27658_7_gram107_run0 0 0 1 7 (-84945490789442) false = box27658_7_gram107_left := by decide +kernel

private def box27658_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram107_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27658_7_gram107_right : Option (Grid 12) := box27658_7_gram107_rightRows.map Grid.ofRows
private theorem box27658_7_gram107_right_eq : splitChild? row27658Orientation.signs box27658_7_gram107_run0 0 0 1 7 (-84945490789442) true = box27658_7_gram107_right := by decide +kernel

private def box27658_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram107_left.bind (run row27658Orientation.signs 7 0x4253847154714371507132707310))).map Grid.toRows)
private def box27658_7_gram108_run0 : Option (Grid 12) := box27658_7_gram108_run0Rows.map Grid.ofRows
private theorem box27658_7_gram108_run0_eq : (box27658_7_gram107_left.bind (run row27658Orientation.signs 7 0x4253847154714371507132707310)) = box27658_7_gram108_run0 := by decide +kernel

private theorem box27658_7_gram108_run : box27658_7_gram107_left.bind (run row27658Orientation.signs 7 0x4253847154714371507132707310) = box27658_7_gram108_run0 :=
  box27658_7_gram108_run0_eq

private def box27658_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram108_run0 0 0 0 7 (107435679388075) false).map Grid.toRows)
private def box27658_7_gram108_left : Option (Grid 12) := box27658_7_gram108_leftRows.map Grid.ofRows
private theorem box27658_7_gram108_left_eq : splitChild? row27658Orientation.signs box27658_7_gram108_run0 0 0 0 7 (107435679388075) false = box27658_7_gram108_left := by decide +kernel

private def box27658_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram108_run0 0 0 0 7 (107435679388075) true).map Grid.toRows)
private def box27658_7_gram108_right : Option (Grid 12) := box27658_7_gram108_rightRows.map Grid.ofRows
private theorem box27658_7_gram108_right_eq : splitChild? row27658Orientation.signs box27658_7_gram108_run0 0 0 0 7 (107435679388075) true = box27658_7_gram108_right := by decide +kernel

private def box27658_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram108_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b59392536152b621b321954065bab296b284b184b6739253905365326132b2815271427150715341b29092708270b1702170b7409740b54095402130b384b0845074b083807376324371407132707310))).map Grid.toRows)
private def box27658_7_gram109_run0 : Option (Grid 12) := box27658_7_gram109_run0Rows.map Grid.ofRows
private theorem box27658_7_gram109_run0_eq : (box27658_7_gram108_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b59392536152b621b321954065bab296b284b184b6739253905365326132b2815271427150715341b29092708270b1702170b7409740b54095402130b384b0845074b083807376324371407132707310)) = box27658_7_gram109_run0 := by decide +kernel

private def box27658_7_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram109_run0.bind (run row27658Orientation.signs 12 0x21b8b296b176b6a5b59392536152b621b321954065bab296))).map Grid.toRows)
private def box27658_7_gram109_run32 : Option (Grid 12) := box27658_7_gram109_run32Rows.map Grid.ofRows
private theorem box27658_7_gram109_run32_eq : (box27658_7_gram109_run0.bind (run row27658Orientation.signs 12 0x21b8b296b176b6a5b59392536152b621b321954065bab296)) = box27658_7_gram109_run32 := by decide +kernel

private theorem box27658_7_gram109_run : box27658_7_gram108_left.bind (run row27658Orientation.signs 44 0x21b8b296b176b6a5b59392536152b621b321954065bab296b284b184b6739253905365326132b2815271427150715341b29092708270b1702170b7409740b54095402130b384b0845074b083807376324371407132707310) = box27658_7_gram109_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x21b8b296b176b6a5b59392536152b621b321954065bab296b284b184b6739253905365326132b2815271427150715341b29092708270b1702170b7409740b54095402130b384b0845074b083807376324371407132707310 box27658_7_gram109_run0_eq (box27658_7_gram109_run32_eq)

def box27658_7_gram109 : Tree 12 := .close 44 0x21b8b296b176b6a5b59392536152b621b321954065bab296b284b184b6739253905365326132b2815271427150715341b29092708270b1702170b7409740b54095402130b384b0845074b083807376324371407132707310
private theorem box27658_7_gram109_checked : box27658_7_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram109_run (by decide +kernel)

private def box27658_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram108_right.bind (run row27658Orientation.signs 11 0x9540b1939053534140319540b3849173437150717310))).map Grid.toRows)
private def box27658_7_gram110_run0 : Option (Grid 12) := box27658_7_gram110_run0Rows.map Grid.ofRows
private theorem box27658_7_gram110_run0_eq : (box27658_7_gram108_right.bind (run row27658Orientation.signs 11 0x9540b1939053534140319540b3849173437150717310)) = box27658_7_gram110_run0 := by decide +kernel

private theorem box27658_7_gram110_run : box27658_7_gram108_right.bind (run row27658Orientation.signs 11 0x9540b1939053534140319540b3849173437150717310) = box27658_7_gram110_run0 :=
  box27658_7_gram110_run0_eq

private def box27658_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram110_run0 0 0 1 7 (-87845440303836) false).map Grid.toRows)
private def box27658_7_gram110_left : Option (Grid 12) := box27658_7_gram110_leftRows.map Grid.ofRows
private theorem box27658_7_gram110_left_eq : splitChild? row27658Orientation.signs box27658_7_gram110_run0 0 0 1 7 (-87845440303836) false = box27658_7_gram110_left := by decide +kernel

private def box27658_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram110_run0 0 0 1 7 (-87845440303836) true).map Grid.toRows)
private def box27658_7_gram110_right : Option (Grid 12) := box27658_7_gram110_rightRows.map Grid.ofRows
private theorem box27658_7_gram110_right_eq : splitChild? row27658Orientation.signs box27658_7_gram110_run0 0 0 1 7 (-87845440303836) true = box27658_7_gram110_right := by decide +kernel

private def box27658_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram110_left.bind (run row27658Orientation.signs 21 0x65939563635265bab6a5b695b5935273653253419540b384507452739053547143715071407132707310))).map Grid.toRows)
private def box27658_7_gram111_run0 : Option (Grid 12) := box27658_7_gram111_run0Rows.map Grid.ofRows
private theorem box27658_7_gram111_run0_eq : (box27658_7_gram110_left.bind (run row27658Orientation.signs 21 0x65939563635265bab6a5b695b5935273653253419540b384507452739053547143715071407132707310)) = box27658_7_gram111_run0 := by decide +kernel

private theorem box27658_7_gram111_run : box27658_7_gram110_left.bind (run row27658Orientation.signs 21 0x65939563635265bab6a5b695b5935273653253419540b384507452739053547143715071407132707310) = box27658_7_gram111_run0 :=
  box27658_7_gram111_run0_eq

def box27658_7_gram111 : Tree 12 := .close 21 0x65939563635265bab6a5b695b5935273653253419540b384507452739053547143715071407132707310
private theorem box27658_7_gram111_checked : box27658_7_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram111_run (by decide +kernel)

private def box27658_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram110_right.bind (run row27658Orientation.signs 32 0xb1626152b13265bab296b376b6a5b695b284b5939253653261328271527142715341b29092702170b740974095402130b384b0845074b083807390537632547143715071407132707310))).map Grid.toRows)
private def box27658_7_gram112_run0 : Option (Grid 12) := box27658_7_gram112_run0Rows.map Grid.ofRows
private theorem box27658_7_gram112_run0_eq : (box27658_7_gram110_right.bind (run row27658Orientation.signs 32 0xb1626152b13265bab296b376b6a5b695b284b5939253653261328271527142715341b29092702170b740974095402130b384b0845074b083807390537632547143715071407132707310)) = box27658_7_gram112_run0 := by decide +kernel

private def box27658_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram112_run0.bind (run row27658Orientation.signs 5 0xb1626152b13265bab296))).map Grid.toRows)
private def box27658_7_gram112_run32 : Option (Grid 12) := box27658_7_gram112_run32Rows.map Grid.ofRows
private theorem box27658_7_gram112_run32_eq : (box27658_7_gram112_run0.bind (run row27658Orientation.signs 5 0xb1626152b13265bab296)) = box27658_7_gram112_run32 := by decide +kernel

private theorem box27658_7_gram112_run : box27658_7_gram110_right.bind (run row27658Orientation.signs 37 0xb1626152b13265bab296b376b6a5b695b284b5939253653261328271527142715341b29092702170b740974095402130b384b0845074b083807390537632547143715071407132707310) = box27658_7_gram112_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb1626152b13265bab296b376b6a5b695b284b5939253653261328271527142715341b29092702170b740974095402130b384b0845074b083807390537632547143715071407132707310 box27658_7_gram112_run0_eq (box27658_7_gram112_run32_eq)

def box27658_7_gram112 : Tree 12 := .close 37 0xb1626152b13265bab296b376b6a5b695b284b5939253653261328271527142715341b29092702170b740974095402130b384b0845074b083807390537632547143715071407132707310
private theorem box27658_7_gram112_checked : box27658_7_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram112_run (by decide +kernel)

def box27658_7_gram110 : Tree 12 := .split 11 0x9540b1939053534140319540b3849173437150717310 1 7 (-87845440303836) box27658_7_gram111 box27658_7_gram112
private theorem box27658_7_gram110_checked : box27658_7_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram110_run box27658_7_gram110_left_eq box27658_7_gram110_right_eq box27658_7_gram111_checked box27658_7_gram112_checked

def box27658_7_gram108 : Tree 12 := .split 7 0x4253847154714371507132707310 0 7 (107435679388075) box27658_7_gram109 box27658_7_gram110
private theorem box27658_7_gram108_checked : box27658_7_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram108_run box27658_7_gram108_left_eq box27658_7_gram108_right_eq box27658_7_gram109_checked box27658_7_gram110_checked

private def box27658_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram107_right.bind (run row27658Orientation.signs 32 0x917497409540b384905353414350954090538672b281827152715071b2909270b1702170974095402130b0845074b0838073425384715471537143715071407132707310))).map Grid.toRows)
private def box27658_7_gram113_run0 : Option (Grid 12) := box27658_7_gram113_run0Rows.map Grid.ofRows
private theorem box27658_7_gram113_run0_eq : (box27658_7_gram107_right.bind (run row27658Orientation.signs 32 0x917497409540b384905353414350954090538672b281827152715071b2909270b1702170974095402130b0845074b0838073425384715471537143715071407132707310)) = box27658_7_gram113_run0 := by decide +kernel

private def box27658_7_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram113_run0.bind (run row27658Orientation.signs 2 0x91749740))).map Grid.toRows)
private def box27658_7_gram113_run32 : Option (Grid 12) := box27658_7_gram113_run32Rows.map Grid.ofRows
private theorem box27658_7_gram113_run32_eq : (box27658_7_gram113_run0.bind (run row27658Orientation.signs 2 0x91749740)) = box27658_7_gram113_run32 := by decide +kernel

private theorem box27658_7_gram113_run : box27658_7_gram107_right.bind (run row27658Orientation.signs 34 0x917497409540b384905353414350954090538672b281827152715071b2909270b1702170974095402130b0845074b0838073425384715471537143715071407132707310) = box27658_7_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x917497409540b384905353414350954090538672b281827152715071b2909270b1702170974095402130b0845074b0838073425384715471537143715071407132707310 box27658_7_gram113_run0_eq (box27658_7_gram113_run32_eq)

private def box27658_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram113_run32 0 0 0 7 (107435679388075) false).map Grid.toRows)
private def box27658_7_gram113_left : Option (Grid 12) := box27658_7_gram113_leftRows.map Grid.ofRows
private theorem box27658_7_gram113_left_eq : splitChild? row27658Orientation.signs box27658_7_gram113_run32 0 0 0 7 (107435679388075) false = box27658_7_gram113_left := by decide +kernel

private def box27658_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram113_run32 0 0 0 7 (107435679388075) true).map Grid.toRows)
private def box27658_7_gram113_right : Option (Grid 12) := box27658_7_gram113_rightRows.map Grid.ofRows
private theorem box27658_7_gram113_right_eq : splitChild? row27658Orientation.signs box27658_7_gram113_run32 0 0 0 7 (107435679388075) true = box27658_7_gram113_right := by decide +kernel

private def box27658_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram113_left.bind (run row27658Orientation.signs 31 0x65bab587b5a6b79665328571b62153219740b296b284b184b193b67365738273817392539053763261325271427140715321327091702170b74097407310))).map Grid.toRows)
private def box27658_7_gram114_run0 : Option (Grid 12) := box27658_7_gram114_run0Rows.map Grid.ofRows
private theorem box27658_7_gram114_run0_eq : (box27658_7_gram113_left.bind (run row27658Orientation.signs 31 0x65bab587b5a6b79665328571b62153219740b296b284b184b193b67365738273817392539053763261325271427140715321327091702170b74097407310)) = box27658_7_gram114_run0 := by decide +kernel

private theorem box27658_7_gram114_run : box27658_7_gram113_left.bind (run row27658Orientation.signs 31 0x65bab587b5a6b79665328571b62153219740b296b284b184b193b67365738273817392539053763261325271427140715321327091702170b74097407310) = box27658_7_gram114_run0 :=
  box27658_7_gram114_run0_eq

def box27658_7_gram114 : Tree 12 := .close 31 0x65bab587b5a6b79665328571b62153219740b296b284b184b193b67365738273817392539053763261325271427140715321327091702170b74097407310
private theorem box27658_7_gram114_checked : box27658_7_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram113_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram114_run (by decide +kernel)

private def box27658_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram113_right.bind (run row27658Orientation.signs 32 0xb296b6a59265b593b683867392536352b321954065ba86b9b296b284b184b193b673925390536532534186219870827042709840b7409740b540b384b08480737632613243715271807150714071327021707310))).map Grid.toRows)
private def box27658_7_gram115_run0 : Option (Grid 12) := box27658_7_gram115_run0Rows.map Grid.ofRows
private theorem box27658_7_gram115_run0_eq : (box27658_7_gram113_right.bind (run row27658Orientation.signs 32 0xb296b6a59265b593b683867392536352b321954065ba86b9b296b284b184b193b673925390536532534186219870827042709840b7409740b540b384b08480737632613243715271807150714071327021707310)) = box27658_7_gram115_run0 := by decide +kernel

private def box27658_7_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram115_run0.bind (run row27658Orientation.signs 10 0xb296b6a59265b593b683867392536352b3219540))).map Grid.toRows)
private def box27658_7_gram115_run32 : Option (Grid 12) := box27658_7_gram115_run32Rows.map Grid.ofRows
private theorem box27658_7_gram115_run32_eq : (box27658_7_gram115_run0.bind (run row27658Orientation.signs 10 0xb296b6a59265b593b683867392536352b3219540)) = box27658_7_gram115_run32 := by decide +kernel

private theorem box27658_7_gram115_run : box27658_7_gram113_right.bind (run row27658Orientation.signs 42 0xb296b6a59265b593b683867392536352b321954065ba86b9b296b284b184b193b673925390536532534186219870827042709840b7409740b540b384b08480737632613243715271807150714071327021707310) = box27658_7_gram115_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb296b6a59265b593b683867392536352b321954065ba86b9b296b284b184b193b673925390536532534186219870827042709840b7409740b540b384b08480737632613243715271807150714071327021707310 box27658_7_gram115_run0_eq (box27658_7_gram115_run32_eq)

def box27658_7_gram115 : Tree 12 := .close 42 0xb296b6a59265b593b683867392536352b321954065ba86b9b296b284b184b193b673925390536532534186219870827042709840b7409740b540b384b08480737632613243715271807150714071327021707310
private theorem box27658_7_gram115_checked : box27658_7_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram113_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram115_run (by decide +kernel)

def box27658_7_gram113 : Tree 12 := .split 34 0x917497409540b384905353414350954090538672b281827152715071b2909270b1702170974095402130b0845074b0838073425384715471537143715071407132707310 0 7 (107435679388075) box27658_7_gram114 box27658_7_gram115
private theorem box27658_7_gram113_checked : box27658_7_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram113_run box27658_7_gram113_left_eq box27658_7_gram113_right_eq box27658_7_gram114_checked box27658_7_gram115_checked

def box27658_7_gram107 : Tree 12 := .split 3 0xb38443505071 1 7 (-84945490789442) box27658_7_gram108 box27658_7_gram113
private theorem box27658_7_gram107_checked : box27658_7_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram103_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram107_run box27658_7_gram107_left_eq box27658_7_gram107_right_eq box27658_7_gram108_checked box27658_7_gram113_checked

def box27658_7_gram103 : Tree 12 := .split 4 0x9753954054718071 0 7 (101683074193722) box27658_7_gram104 box27658_7_gram107
private theorem box27658_7_gram103_checked : box27658_7_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram102_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram103_run box27658_7_gram103_left_eq box27658_7_gram103_right_eq box27658_7_gram104_checked box27658_7_gram107_checked

private def box27658_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram102_right.bind (run row27658Orientation.signs 6 0x213076535471327097307310))).map Grid.toRows)
private def box27658_7_gram116_run0 : Option (Grid 12) := box27658_7_gram116_run0Rows.map Grid.ofRows
private theorem box27658_7_gram116_run0_eq : (box27658_7_gram102_right.bind (run row27658Orientation.signs 6 0x213076535471327097307310)) = box27658_7_gram116_run0 := by decide +kernel

private theorem box27658_7_gram116_run : box27658_7_gram102_right.bind (run row27658Orientation.signs 6 0x213076535471327097307310) = box27658_7_gram116_run0 :=
  box27658_7_gram116_run0_eq

private def box27658_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram116_run0 0 0 0 7 (101683074193722) false).map Grid.toRows)
private def box27658_7_gram116_left : Option (Grid 12) := box27658_7_gram116_leftRows.map Grid.ofRows
private theorem box27658_7_gram116_left_eq : splitChild? row27658Orientation.signs box27658_7_gram116_run0 0 0 0 7 (101683074193722) false = box27658_7_gram116_left := by decide +kernel

private def box27658_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram116_run0 0 0 0 7 (101683074193722) true).map Grid.toRows)
private def box27658_7_gram116_right : Option (Grid 12) := box27658_7_gram116_rightRows.map Grid.ofRows
private theorem box27658_7_gram116_right_eq : splitChild? row27658Orientation.signs box27658_7_gram116_run0 0 0 0 7 (101683074193722) true = box27658_7_gram116_right := by decide +kernel

private def box27658_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram116_left.bind (run row27658Orientation.signs 32 0xb296b621b2966132b690954061976097b2847632b28150719231b2909270b170917097403210b0845074b0838073765382715271427140714251327021707310))).map Grid.toRows)
private def box27658_7_gram117_run0 : Option (Grid 12) := box27658_7_gram117_run0Rows.map Grid.ofRows
private theorem box27658_7_gram117_run0_eq : (box27658_7_gram116_left.bind (run row27658Orientation.signs 32 0xb296b621b2966132b690954061976097b2847632b28150719231b2909270b170917097403210b0845074b0838073765382715271427140714251327021707310)) = box27658_7_gram117_run0 := by decide +kernel

private theorem box27658_7_gram117_run : box27658_7_gram116_left.bind (run row27658Orientation.signs 32 0xb296b621b2966132b690954061976097b2847632b28150719231b2909270b170917097403210b0845074b0838073765382715271427140714251327021707310) = box27658_7_gram117_run0 :=
  box27658_7_gram117_run0_eq

private def box27658_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram117_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27658_7_gram117_left : Option (Grid 12) := box27658_7_gram117_leftRows.map Grid.ofRows
private theorem box27658_7_gram117_left_eq : splitChild? row27658Orientation.signs box27658_7_gram117_run0 0 0 1 7 (-73345692731867) false = box27658_7_gram117_left := by decide +kernel

private def box27658_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram117_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27658_7_gram117_right : Option (Grid 12) := box27658_7_gram117_rightRows.map Grid.ofRows
private theorem box27658_7_gram117_right_eq : splitChild? row27658Orientation.signs box27658_7_gram117_run0 0 0 1 7 (-73345692731867) true = box27658_7_gram117_right := by decide +kernel

private def box27658_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram117_left.bind (run row27658Orientation.signs 32 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b28491748193925361328471b621b521827098409740954053103210b296b284b184807392538132613284715471827152714271807150714071b6215321b17021707310))).map Grid.toRows)
private def box27658_7_gram118_run0 : Option (Grid 12) := box27658_7_gram118_run0Rows.map Grid.ofRows
private theorem box27658_7_gram118_run0_eq : (box27658_7_gram117_left.bind (run row27658Orientation.signs 32 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b28491748193925361328471b621b521827098409740954053103210b296b284b184807392538132613284715471827152714271807150714071b6215321b17021707310)) = box27658_7_gram118_run0 := by decide +kernel

private def box27658_7_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram118_run0.bind (run row27658Orientation.signs 21 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b2849174))).map Grid.toRows)
private def box27658_7_gram118_run32 : Option (Grid 12) := box27658_7_gram118_run32Rows.map Grid.ofRows
private theorem box27658_7_gram118_run32_eq : (box27658_7_gram118_run0.bind (run row27658Orientation.signs 21 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b2849174)) = box27658_7_gram118_run32 := by decide +kernel

private theorem box27658_7_gram118_run : box27658_7_gram117_left.bind (run row27658Orientation.signs 53 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b28491748193925361328471b621b521827098409740954053103210b296b284b184807392538132613284715471827152714271807150714071b6215321b17021707310) = box27658_7_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b28491748193925361328471b621b521827098409740954053103210b296b284b184807392538132613284715471827152714271807150714071b6215321b17021707310 box27658_7_gram118_run0_eq (box27658_7_gram118_run32_eq)

def box27658_7_gram118 : Tree 12 := .close 53 0x8271826121ba86b96197a265a165b284819391b2b1826152847182717621984065ba6197b296b28491748193925361328471b621b521827098409740954053103210b296b284b184807392538132613284715471827152714271807150714071b6215321b17021707310
private theorem box27658_7_gram118_checked : box27658_7_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram118_run (by decide +kernel)

private def box27658_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram117_right.bind (run row27658Orientation.signs 26 0x32b8b397b387b796b29692538271b6217621b7409740954053103210b28481326132547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_7_gram119_run0 : Option (Grid 12) := box27658_7_gram119_run0Rows.map Grid.ofRows
private theorem box27658_7_gram119_run0_eq : (box27658_7_gram117_right.bind (run row27658Orientation.signs 26 0x32b8b397b387b796b29692538271b6217621b7409740954053103210b28481326132547182715271427150714071327021707310)) = box27658_7_gram119_run0 := by decide +kernel

private theorem box27658_7_gram119_run : box27658_7_gram117_right.bind (run row27658Orientation.signs 26 0x32b8b397b387b796b29692538271b6217621b7409740954053103210b28481326132547182715271427150714071327021707310) = box27658_7_gram119_run0 :=
  box27658_7_gram119_run0_eq

def box27658_7_gram119 : Tree 12 := .close 26 0x32b8b397b387b796b29692538271b6217621b7409740954053103210b28481326132547182715271427150714071327021707310
private theorem box27658_7_gram119_checked : box27658_7_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram119_run (by decide +kernel)

def box27658_7_gram117 : Tree 12 := .split 32 0xb296b621b2966132b690954061976097b2847632b28150719231b2909270b170917097403210b0845074b0838073765382715271427140714251327021707310 1 7 (-73345692731867) box27658_7_gram118 box27658_7_gram119
private theorem box27658_7_gram117_checked : box27658_7_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram117_run box27658_7_gram117_left_eq box27658_7_gram117_right_eq box27658_7_gram118_checked box27658_7_gram119_checked

private def box27658_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram116_right.bind (run row27658Orientation.signs 21 0xb281b29092708270b17021704350974095402130b0845074b08380734253437180715071407132707310))).map Grid.toRows)
private def box27658_7_gram120_run0 : Option (Grid 12) := box27658_7_gram120_run0Rows.map Grid.ofRows
private theorem box27658_7_gram120_run0_eq : (box27658_7_gram116_right.bind (run row27658Orientation.signs 21 0xb281b29092708270b17021704350974095402130b0845074b08380734253437180715071407132707310)) = box27658_7_gram120_run0 := by decide +kernel

private theorem box27658_7_gram120_run : box27658_7_gram116_right.bind (run row27658Orientation.signs 21 0xb281b29092708270b17021704350974095402130b0845074b08380734253437180715071407132707310) = box27658_7_gram120_run0 :=
  box27658_7_gram120_run0_eq

private def box27658_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram120_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27658_7_gram120_left : Option (Grid 12) := box27658_7_gram120_leftRows.map Grid.ofRows
private theorem box27658_7_gram120_left_eq : splitChild? row27658Orientation.signs box27658_7_gram120_run0 0 0 1 7 (-73345692731867) false = box27658_7_gram120_left := by decide +kernel

private def box27658_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram120_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27658_7_gram120_right : Option (Grid 12) := box27658_7_gram120_rightRows.map Grid.ofRows
private theorem box27658_7_gram120_right_eq : splitChild? row27658Orientation.signs box27658_7_gram120_run0 0 0 1 7 (-73345692731867) true = box27658_7_gram120_right := by decide +kernel

private def box27658_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram120_left.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253905365326132b170b7409740b54095405310b384b284b184b0848073905361527632653285718471547143718271527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_7_gram121_run0 : Option (Grid 12) := box27658_7_gram121_run0Rows.map Grid.ofRows
private theorem box27658_7_gram121_run0_eq : (box27658_7_gram120_left.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253905365326132b170b7409740b54095405310b384b284b184b0848073905361527632653285718471547143718271527142718071507140715321327021707310)) = box27658_7_gram121_run0 := by decide +kernel

private def box27658_7_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram121_run0.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253))).map Grid.toRows)
private def box27658_7_gram121_run32 : Option (Grid 12) := box27658_7_gram121_run32Rows.map Grid.ofRows
private theorem box27658_7_gram121_run32_eq : (box27658_7_gram121_run0.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253)) = box27658_7_gram121_run32 := by decide +kernel

private def box27658_7_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram121_run32.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b621))).map Grid.toRows)
private def box27658_7_gram121_run64 : Option (Grid 12) := box27658_7_gram121_run64Rows.map Grid.ofRows
private theorem box27658_7_gram121_run64_eq : (box27658_7_gram121_run32.bind (run row27658Orientation.signs 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b621)) = box27658_7_gram121_run64 := by decide +kernel

private theorem box27658_7_gram121_run : box27658_7_gram120_left.bind (run row27658Orientation.signs 96 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253905365326132b170b7409740b54095405310b384b284b184b0848073905361527632653285718471547143718271527142718071507140715321327021707310) = box27658_7_gram121_run64 :=
  run_from_eq row27658Orientation.signs 32 64 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253905365326132b170b7409740b54095405310b384b284b184b0848073905361527632653285718471547143718271527142718071507140715321327021707310 box27658_7_gram121_run0_eq (run_from_eq row27658Orientation.signs 32 32 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253 box27658_7_gram121_run32_eq (box27658_7_gram121_run64_eq))

def box27658_7_gram121 : Tree 12 := .close 96 0x706260527651605165bab587b5a66175b721b621762165bab2969265b684b184645361526471b62186217621b17065ba86b9b7966152b62165bab2966152b62165bab2966152b62165bab2966152b62165bab296b6216197b29691749253b6219840974095406197b296917492539053b6426471974095406497b296b6739253905365326132b170b7409740b54095405310b384b284b184b0848073905361527632653285718471547143718271527142718071507140715321327021707310
private theorem box27658_7_gram121_checked : box27658_7_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram121_run (by decide +kernel)

private def box27658_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram120_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271b62195406197b296b284b1849174b67392539053813284718271b170b7409740b54095405310b084807376328132547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_7_gram122_run0 : Option (Grid 12) := box27658_7_gram122_run0Rows.map Grid.ofRows
private theorem box27658_7_gram122_run0_eq : (box27658_7_gram120_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271b62195406197b296b284b1849174b67392539053813284718271b170b7409740b54095405310b084807376328132547182715271427150714071327021707310)) = box27658_7_gram122_run0 := by decide +kernel

private def box27658_7_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram122_run0.bind (run row27658Orientation.signs 19 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271))).map Grid.toRows)
private def box27658_7_gram122_run32 : Option (Grid 12) := box27658_7_gram122_run32Rows.map Grid.ofRows
private theorem box27658_7_gram122_run32_eq : (box27658_7_gram122_run0.bind (run row27658Orientation.signs 19 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271)) = box27658_7_gram122_run32 := by decide +kernel

private theorem box27658_7_gram122_run : box27658_7_gram120_right.bind (run row27658Orientation.signs 51 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271b62195406197b296b284b1849174b67392539053813284718271b170b7409740b54095405310b084807376328132547182715271427150714071327021707310) = box27658_7_gram122_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271b62195406197b296b284b1849174b67392539053813284718271b170b7409740b54095405310b084807376328132547182715271427150714071327021707310 box27658_7_gram122_run0_eq (box27658_7_gram122_run32_eq)

def box27658_7_gram122 : Tree 12 := .close 51 0x21b8b2969265b1748193925391b2b182b7219840954065bab296b18492539053813284718271b62195406197b296b284b1849174b67392539053813284718271b170b7409740b54095405310b084807376328132547182715271427150714071327021707310
private theorem box27658_7_gram122_checked : box27658_7_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram120_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram122_run (by decide +kernel)

def box27658_7_gram120 : Tree 12 := .split 21 0xb281b29092708270b17021704350974095402130b0845074b08380734253437180715071407132707310 1 7 (-73345692731867) box27658_7_gram121 box27658_7_gram122
private theorem box27658_7_gram120_checked : box27658_7_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram120_run box27658_7_gram120_left_eq box27658_7_gram120_right_eq box27658_7_gram121_checked box27658_7_gram122_checked

def box27658_7_gram116 : Tree 12 := .split 6 0x213076535471327097307310 0 7 (101683074193722) box27658_7_gram117 box27658_7_gram120
private theorem box27658_7_gram116_checked : box27658_7_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram116_run box27658_7_gram116_left_eq box27658_7_gram116_right_eq box27658_7_gram117_checked box27658_7_gram120_checked

def box27658_7_gram102 : Tree 12 := .split 0 0x0 1 7 (-79145591760654) box27658_7_gram103 box27658_7_gram116
theorem box27658_7_gram102_checked : box27658_7_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram96_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram102_run box27658_7_gram102_left_eq box27658_7_gram102_right_eq box27658_7_gram103_checked box27658_7_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
