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
private def box27658_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram114_left.bind (run row27658Orientation.signs 3 0xb38454715071))).map Grid.toRows)
private def box27658_10_gram115_run0 : Option (Grid 12) := box27658_10_gram115_run0Rows.map Grid.ofRows
private theorem box27658_10_gram115_run0_eq : (box27658_10_gram114_left.bind (run row27658Orientation.signs 3 0xb38454715071)) = box27658_10_gram115_run0 := by decide +kernel

private theorem box27658_10_gram115_run : box27658_10_gram114_left.bind (run row27658Orientation.signs 3 0xb38454715071) = box27658_10_gram115_run0 :=
  box27658_10_gram115_run0_eq

private def box27658_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram115_run0 0 0 0 7 (102383735640850) false).map Grid.toRows)
private def box27658_10_gram115_left : Option (Grid 12) := box27658_10_gram115_leftRows.map Grid.ofRows
private theorem box27658_10_gram115_left_eq : splitChild? row27658Orientation.signs box27658_10_gram115_run0 0 0 0 7 (102383735640850) false = box27658_10_gram115_left := by decide +kernel

private def box27658_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram115_run0 0 0 0 7 (102383735640850) true).map Grid.toRows)
private def box27658_10_gram115_right : Option (Grid 12) := box27658_10_gram115_rightRows.map Grid.ofRows
private theorem box27658_10_gram115_right_eq : splitChild? row27658Orientation.signs box27658_10_gram115_run0 0 0 0 7 (102383735640850) true = box27658_10_gram115_right := by decide +kernel

private def box27658_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram115_left.bind (run row27658Orientation.signs 13 0xb193b384425143509540914021305074b0838073407132707310))).map Grid.toRows)
private def box27658_10_gram116_run0 : Option (Grid 12) := box27658_10_gram116_run0Rows.map Grid.ofRows
private theorem box27658_10_gram116_run0_eq : (box27658_10_gram115_left.bind (run row27658Orientation.signs 13 0xb193b384425143509540914021305074b0838073407132707310)) = box27658_10_gram116_run0 := by decide +kernel

private theorem box27658_10_gram116_run : box27658_10_gram115_left.bind (run row27658Orientation.signs 13 0xb193b384425143509540914021305074b0838073407132707310) = box27658_10_gram116_run0 :=
  box27658_10_gram116_run0_eq

private def box27658_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram116_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27658_10_gram116_left : Option (Grid 12) := box27658_10_gram116_leftRows.map Grid.ofRows
private theorem box27658_10_gram116_left_eq : splitChild? row27658Orientation.signs box27658_10_gram116_run0 0 0 1 7 (-86665350417713) false = box27658_10_gram116_left := by decide +kernel

private def box27658_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram116_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27658_10_gram116_right : Option (Grid 12) := box27658_10_gram116_rightRows.map Grid.ofRows
private theorem box27658_10_gram116_right_eq : splitChild? row27658Orientation.signs box27658_10_gram116_run0 0 0 1 7 (-86665350417713) true = box27658_10_gram116_right := by decide +kernel

private def box27658_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram116_left.bind (run row27658Orientation.signs 29 0x917597409540b3849053435095409053b28150715341b2909540b084507480739253847154714371827152718071507140715321327021707310))).map Grid.toRows)
private def box27658_10_gram117_run0 : Option (Grid 12) := box27658_10_gram117_run0Rows.map Grid.ofRows
private theorem box27658_10_gram117_run0_eq : (box27658_10_gram116_left.bind (run row27658Orientation.signs 29 0x917597409540b3849053435095409053b28150715341b2909540b084507480739253847154714371827152718071507140715321327021707310)) = box27658_10_gram117_run0 := by decide +kernel

private theorem box27658_10_gram117_run : box27658_10_gram116_left.bind (run row27658Orientation.signs 29 0x917597409540b3849053435095409053b28150715341b2909540b084507480739253847154714371827152718071507140715321327021707310) = box27658_10_gram117_run0 :=
  box27658_10_gram117_run0_eq

private def box27658_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram117_run0 0 0 0 7 (96813877299664) false).map Grid.toRows)
private def box27658_10_gram117_left : Option (Grid 12) := box27658_10_gram117_leftRows.map Grid.ofRows
private theorem box27658_10_gram117_left_eq : splitChild? row27658Orientation.signs box27658_10_gram117_run0 0 0 0 7 (96813877299664) false = box27658_10_gram117_left := by decide +kernel

private def box27658_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram117_run0 0 0 0 7 (96813877299664) true).map Grid.toRows)
private def box27658_10_gram117_right : Option (Grid 12) := box27658_10_gram117_rightRows.map Grid.ofRows
private theorem box27658_10_gram117_right_eq : splitChild? row27658Orientation.signs box27658_10_gram117_run0 0 0 0 7 (96813877299664) true = box27658_10_gram117_right := by decide +kernel

private def box27658_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram117_left.bind (run row27658Orientation.signs 32 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253b62153219870847082709170a9509740b5409540b296b284b184b084b19382738173807392539053a05261325271427150714071532132709170217097407310))).map Grid.toRows)
private def box27658_10_gram118_run0 : Option (Grid 12) := box27658_10_gram118_run0Rows.map Grid.ofRows
private theorem box27658_10_gram118_run0_eq : (box27658_10_gram117_left.bind (run row27658Orientation.signs 32 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253b62153219870847082709170a9509740b5409540b296b284b184b084b19382738173807392539053a05261325271427150714071532132709170217097407310)) = box27658_10_gram118_run0 := by decide +kernel

private def box27658_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram118_run0.bind (run row27658Orientation.signs 16 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253))).map Grid.toRows)
private def box27658_10_gram118_run32 : Option (Grid 12) := box27658_10_gram118_run32Rows.map Grid.ofRows
private theorem box27658_10_gram118_run32_eq : (box27658_10_gram118_run0.bind (run row27658Orientation.signs 16 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253)) = box27658_10_gram118_run32 := by decide +kernel

private theorem box27658_10_gram118_run : box27658_10_gram117_left.bind (run row27658Orientation.signs 48 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253b62153219870847082709170a9509740b5409540b296b284b184b084b19382738173807392539053a05261325271427150714071532132709170217097407310) = box27658_10_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253b62153219870847082709170a9509740b5409540b296b284b184b084b19382738173807392539053a05261325271427150714071532132709170217097407310 box27658_10_gram118_run0_eq (box27658_10_gram118_run32_eq)

def box27658_10_gram118 : Tree 12 := .close 48 0xa16565936193a1b291b2b182956263526152b28165bab296a296b18481939253b62153219870847082709170a9509740b5409540b296b284b184b084b19382738173807392539053a05261325271427150714071532132709170217097407310
private theorem box27658_10_gram118_checked : box27658_10_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram118_run (by decide +kernel)

private def box27658_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram117_right.bind (run row27658Orientation.signs 32 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184b593817392539053653284715341b6218270427095408130b296b284b184b1939173807361324371827152718071507140719270427032709170217097407310))).map Grid.toRows)
private def box27658_10_gram119_run0 : Option (Grid 12) := box27658_10_gram119_run0Rows.map Grid.ofRows
private theorem box27658_10_gram119_run0_eq : (box27658_10_gram117_right.bind (run row27658Orientation.signs 32 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184b593817392539053653284715341b6218270427095408130b296b284b184b1939173807361324371827152718071507140719270427032709170217097407310)) = box27658_10_gram119_run0 := by decide +kernel

private def box27658_10_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram119_run0.bind (run row27658Orientation.signs 14 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184))).map Grid.toRows)
private def box27658_10_gram119_run32 : Option (Grid 12) := box27658_10_gram119_run32Rows.map Grid.ofRows
private theorem box27658_10_gram119_run32_eq : (box27658_10_gram119_run0.bind (run row27658Orientation.signs 14 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184)) = box27658_10_gram119_run32 := by decide +kernel

private theorem box27658_10_gram119_run : box27658_10_gram117_right.bind (run row27658Orientation.signs 46 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184b593817392539053653284715341b6218270427095408130b296b284b184b1939173807361324371827152718071507140719270427032709170217097407310) = box27658_10_gram119_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184b593817392539053653284715341b6218270427095408130b296b284b184b1939173807361324371827152718071507140719270427032709170217097407310 box27658_10_gram119_run0_eq (box27658_10_gram119_run32_eq)

def box27658_10_gram119 : Tree 12 := .close 46 0x96539562635265bab5a6b6a5b593b621b321954065bab296b284b184b593817392539053653284715341b6218270427095408130b296b284b184b1939173807361324371827152718071507140719270427032709170217097407310
private theorem box27658_10_gram119_checked : box27658_10_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram119_run (by decide +kernel)

def box27658_10_gram117 : Tree 12 := .split 29 0x917597409540b3849053435095409053b28150715341b2909540b084507480739253847154714371827152718071507140715321327021707310 0 7 (96813877299664) box27658_10_gram118 box27658_10_gram119
private theorem box27658_10_gram117_checked : box27658_10_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram117_run box27658_10_gram117_left_eq box27658_10_gram117_right_eq box27658_10_gram118_checked box27658_10_gram119_checked

private def box27658_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram116_right.bind (run row27658Orientation.signs 17 0x95409053b281b29095405310b0848073807284715471827152715071407121707310))).map Grid.toRows)
private def box27658_10_gram120_run0 : Option (Grid 12) := box27658_10_gram120_run0Rows.map Grid.ofRows
private theorem box27658_10_gram120_run0_eq : (box27658_10_gram116_right.bind (run row27658Orientation.signs 17 0x95409053b281b29095405310b0848073807284715471827152715071407121707310)) = box27658_10_gram120_run0 := by decide +kernel

private theorem box27658_10_gram120_run : box27658_10_gram116_right.bind (run row27658Orientation.signs 17 0x95409053b281b29095405310b0848073807284715471827152715071407121707310) = box27658_10_gram120_run0 :=
  box27658_10_gram120_run0_eq

private def box27658_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram120_run0 0 0 0 7 (96813877299664) false).map Grid.toRows)
private def box27658_10_gram120_left : Option (Grid 12) := box27658_10_gram120_leftRows.map Grid.ofRows
private theorem box27658_10_gram120_left_eq : splitChild? row27658Orientation.signs box27658_10_gram120_run0 0 0 0 7 (96813877299664) false = box27658_10_gram120_left := by decide +kernel

private def box27658_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram120_run0 0 0 0 7 (96813877299664) true).map Grid.toRows)
private def box27658_10_gram120_right : Option (Grid 12) := box27658_10_gram120_rightRows.map Grid.ofRows
private theorem box27658_10_gram120_right_eq : splitChild? row27658Orientation.signs box27658_10_gram120_run0 0 0 0 7 (96813877299664) true = box27658_10_gram120_right := by decide +kernel

private def box27658_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram120_left.bind (run row27658Orientation.signs 32 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296b184859392538132b621762153219870847082709840b74097409540b296b284b184827381738073925390536132527142715071407153213270b17021707310))).map Grid.toRows)
private def box27658_10_gram121_run0 : Option (Grid 12) := box27658_10_gram121_run0Rows.map Grid.ofRows
private theorem box27658_10_gram121_run0_eq : (box27658_10_gram120_left.bind (run row27658Orientation.signs 32 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296b184859392538132b621762153219870847082709840b74097409540b296b284b184827381738073925390536132527142715071407153213270b17021707310)) = box27658_10_gram121_run0 := by decide +kernel

private def box27658_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram121_run0.bind (run row27658Orientation.signs 16 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296))).map Grid.toRows)
private def box27658_10_gram121_run32 : Option (Grid 12) := box27658_10_gram121_run32Rows.map Grid.ofRows
private theorem box27658_10_gram121_run32_eq : (box27658_10_gram121_run0.bind (run row27658Orientation.signs 16 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296)) = box27658_10_gram121_run32 := by decide +kernel

private theorem box27658_10_gram121_run : box27658_10_gram120_left.bind (run row27658Orientation.signs 48 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296b184859392538132b621762153219870847082709840b74097409540b296b284b184827381738073925390536132527142715071407153213270b17021707310) = box27658_10_gram121_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296b184859392538132b621762153219870847082709840b74097409540b296b284b184827381738073925390536132527142715071407153213270b17021707310 box27658_10_gram121_run0_eq (box27658_10_gram121_run32_eq)

def box27658_10_gram121 : Tree 12 := .close 48 0x816261528132613282b18271862165ba86b932b821b8b397b587b387b796b296b184859392538132b621762153219870847082709840b74097409540b296b284b184827381738073925390536132527142715071407153213270b17021707310
private theorem box27658_10_gram121_checked : box27658_10_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram121_run (by decide +kernel)

private def box27658_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram120_right.bind (run row27658Orientation.signs 27 0x84b282b1b2818471b296b184925381328471b62153218270b296b284b184827381738073925361325271427180713270b17021707310))).map Grid.toRows)
private def box27658_10_gram122_run0 : Option (Grid 12) := box27658_10_gram122_run0Rows.map Grid.ofRows
private theorem box27658_10_gram122_run0_eq : (box27658_10_gram120_right.bind (run row27658Orientation.signs 27 0x84b282b1b2818471b296b184925381328471b62153218270b296b284b184827381738073925361325271427180713270b17021707310)) = box27658_10_gram122_run0 := by decide +kernel

private theorem box27658_10_gram122_run : box27658_10_gram120_right.bind (run row27658Orientation.signs 27 0x84b282b1b2818471b296b184925381328471b62153218270b296b284b184827381738073925361325271427180713270b17021707310) = box27658_10_gram122_run0 :=
  box27658_10_gram122_run0_eq

def box27658_10_gram122 : Tree 12 := .close 27 0x84b282b1b2818471b296b184925381328471b62153218270b296b284b184827381738073925361325271427180713270b17021707310
private theorem box27658_10_gram122_checked : box27658_10_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram122_run (by decide +kernel)

def box27658_10_gram120 : Tree 12 := .split 17 0x95409053b281b29095405310b0848073807284715471827152715071407121707310 0 7 (96813877299664) box27658_10_gram121 box27658_10_gram122
private theorem box27658_10_gram120_checked : box27658_10_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram120_run box27658_10_gram120_left_eq box27658_10_gram120_right_eq box27658_10_gram121_checked box27658_10_gram122_checked

def box27658_10_gram116 : Tree 12 := .split 13 0xb193b384425143509540914021305074b0838073407132707310 1 7 (-86665350417713) box27658_10_gram117 box27658_10_gram120
private theorem box27658_10_gram116_checked : box27658_10_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram115_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram116_run box27658_10_gram116_left_eq box27658_10_gram116_right_eq box27658_10_gram117_checked box27658_10_gram120_checked

private def box27658_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram115_right.bind (run row27658Orientation.signs 5 0x97534350954080715071))).map Grid.toRows)
private def box27658_10_gram123_run0 : Option (Grid 12) := box27658_10_gram123_run0Rows.map Grid.ofRows
private theorem box27658_10_gram123_run0_eq : (box27658_10_gram115_right.bind (run row27658Orientation.signs 5 0x97534350954080715071)) = box27658_10_gram123_run0 := by decide +kernel

private theorem box27658_10_gram123_run : box27658_10_gram115_right.bind (run row27658Orientation.signs 5 0x97534350954080715071) = box27658_10_gram123_run0 :=
  box27658_10_gram123_run0_eq

private def box27658_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram123_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27658_10_gram123_left : Option (Grid 12) := box27658_10_gram123_leftRows.map Grid.ofRows
private theorem box27658_10_gram123_left_eq : splitChild? row27658Orientation.signs box27658_10_gram123_run0 0 0 1 7 (-86665350417713) false = box27658_10_gram123_left := by decide +kernel

private def box27658_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram123_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27658_10_gram123_right : Option (Grid 12) := box27658_10_gram123_rightRows.map Grid.ofRows
private theorem box27658_10_gram123_right_eq : splitChild? row27658Orientation.signs box27658_10_gram123_run0 0 0 1 7 (-86665350417713) true = box27658_10_gram123_right := by decide +kernel

private def box27658_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram123_left.bind (run row27658Orientation.signs 17 0x954090535341504140319540b1848653425385718471547143718071507132707310))).map Grid.toRows)
private def box27658_10_gram124_run0 : Option (Grid 12) := box27658_10_gram124_run0Rows.map Grid.ofRows
private theorem box27658_10_gram124_run0_eq : (box27658_10_gram123_left.bind (run row27658Orientation.signs 17 0x954090535341504140319540b1848653425385718471547143718071507132707310)) = box27658_10_gram124_run0 := by decide +kernel

private theorem box27658_10_gram124_run : box27658_10_gram123_left.bind (run row27658Orientation.signs 17 0x954090535341504140319540b1848653425385718471547143718071507132707310) = box27658_10_gram124_run0 :=
  box27658_10_gram124_run0_eq

private def box27658_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram124_run0 0 0 0 7 (107953593982036) false).map Grid.toRows)
private def box27658_10_gram124_left : Option (Grid 12) := box27658_10_gram124_leftRows.map Grid.ofRows
private theorem box27658_10_gram124_left_eq : splitChild? row27658Orientation.signs box27658_10_gram124_run0 0 0 0 7 (107953593982036) false = box27658_10_gram124_left := by decide +kernel

private def box27658_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram124_run0 0 0 0 7 (107953593982036) true).map Grid.toRows)
private def box27658_10_gram124_right : Option (Grid 12) := box27658_10_gram124_rightRows.map Grid.ofRows
private theorem box27658_10_gram124_right_eq : splitChild? row27658Orientation.signs box27658_10_gram124_run0 0 0 0 7 (107953593982036) true = box27658_10_gram124_right := by decide +kernel

private def box27658_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram124_left.bind (run row27658Orientation.signs 9 0x974095402174905353414270437140717310))).map Grid.toRows)
private def box27658_10_gram125_run0 : Option (Grid 12) := box27658_10_gram125_run0Rows.map Grid.ofRows
private theorem box27658_10_gram125_run0_eq : (box27658_10_gram124_left.bind (run row27658Orientation.signs 9 0x974095402174905353414270437140717310)) = box27658_10_gram125_run0 := by decide +kernel

private theorem box27658_10_gram125_run : box27658_10_gram124_left.bind (run row27658Orientation.signs 9 0x974095402174905353414270437140717310) = box27658_10_gram125_run0 :=
  box27658_10_gram125_run0_eq

private def box27658_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram125_run0 0 0 1 7 (-89495333670143) false).map Grid.toRows)
private def box27658_10_gram125_left : Option (Grid 12) := box27658_10_gram125_leftRows.map Grid.ofRows
private theorem box27658_10_gram125_left_eq : splitChild? row27658Orientation.signs box27658_10_gram125_run0 0 0 1 7 (-89495333670143) false = box27658_10_gram125_left := by decide +kernel

private def box27658_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram125_run0 0 0 1 7 (-89495333670143) true).map Grid.toRows)
private def box27658_10_gram125_right : Option (Grid 12) := box27658_10_gram125_rightRows.map Grid.ofRows
private theorem box27658_10_gram125_right_eq : splitChild? row27658Orientation.signs box27658_10_gram125_run0 0 0 1 7 (-89495333670143) true = box27658_10_gram125_right := by decide +kernel

private def box27658_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram125_left.bind (run row27658Orientation.signs 24 0x659395636352954065bab6a5b695b59390536532507153419540b3845074905354714371527150714071327021707310))).map Grid.toRows)
private def box27658_10_gram126_run0 : Option (Grid 12) := box27658_10_gram126_run0Rows.map Grid.ofRows
private theorem box27658_10_gram126_run0_eq : (box27658_10_gram125_left.bind (run row27658Orientation.signs 24 0x659395636352954065bab6a5b695b59390536532507153419540b3845074905354714371527150714071327021707310)) = box27658_10_gram126_run0 := by decide +kernel

private theorem box27658_10_gram126_run : box27658_10_gram125_left.bind (run row27658Orientation.signs 24 0x659395636352954065bab6a5b695b59390536532507153419540b3845074905354714371527150714071327021707310) = box27658_10_gram126_run0 :=
  box27658_10_gram126_run0_eq

def box27658_10_gram126 : Tree 12 := .close 24 0x659395636352954065bab6a5b695b59390536532507153419540b3845074905354714371527150714071327021707310
private theorem box27658_10_gram126_checked : box27658_10_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram126_run (by decide +kernel)

private def box27658_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram125_right.bind (run row27658Orientation.signs 32 0x9562954065bab6a5b593b6838673925390538632653253418621b6708270b74095406097b384b084b0838073763261328471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_10_gram127_run0 : Option (Grid 12) := box27658_10_gram127_run0Rows.map Grid.ofRows
private theorem box27658_10_gram127_run0_eq : (box27658_10_gram125_right.bind (run row27658Orientation.signs 32 0x9562954065bab6a5b593b6838673925390538632653253418621b6708270b74095406097b384b084b0838073763261328471547143718271527150714071327021707310)) = box27658_10_gram127_run0 := by decide +kernel

private def box27658_10_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram127_run0.bind (run row27658Orientation.signs 2 0x95629540))).map Grid.toRows)
private def box27658_10_gram127_run32 : Option (Grid 12) := box27658_10_gram127_run32Rows.map Grid.ofRows
private theorem box27658_10_gram127_run32_eq : (box27658_10_gram127_run0.bind (run row27658Orientation.signs 2 0x95629540)) = box27658_10_gram127_run32 := by decide +kernel

private theorem box27658_10_gram127_run : box27658_10_gram125_right.bind (run row27658Orientation.signs 34 0x9562954065bab6a5b593b6838673925390538632653253418621b6708270b74095406097b384b084b0838073763261328471547143718271527150714071327021707310) = box27658_10_gram127_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x9562954065bab6a5b593b6838673925390538632653253418621b6708270b74095406097b384b084b0838073763261328471547143718271527150714071327021707310 box27658_10_gram127_run0_eq (box27658_10_gram127_run32_eq)

def box27658_10_gram127 : Tree 12 := .close 34 0x9562954065bab6a5b593b6838673925390538632653253418621b6708270b74095406097b384b084b0838073763261328471547143718271527150714071327021707310
private theorem box27658_10_gram127_checked : box27658_10_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram127_run (by decide +kernel)

def box27658_10_gram125 : Tree 12 := .split 9 0x974095402174905353414270437140717310 1 7 (-89495333670143) box27658_10_gram126 box27658_10_gram127
private theorem box27658_10_gram125_checked : box27658_10_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram124_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram125_run box27658_10_gram125_left_eq box27658_10_gram125_right_eq box27658_10_gram126_checked box27658_10_gram127_checked

private def box27658_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram124_right.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290927042709740954065bab695b593b0835273905365326132534150414031862182709540b3845273617321735073905376324371827180715071327021707310))).map Grid.toRows)
private def box27658_10_gram128_run0 : Option (Grid 12) := box27658_10_gram128_run0Rows.map Grid.ofRows
private theorem box27658_10_gram128_run0_eq : (box27658_10_gram124_right.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290927042709740954065bab695b593b0835273905365326132534150414031862182709540b3845273617321735073905376324371827180715071327021707310)) = box27658_10_gram128_run0 := by decide +kernel

private def box27658_10_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram128_run0.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290))).map Grid.toRows)
private def box27658_10_gram128_run32 : Option (Grid 12) := box27658_10_gram128_run32Rows.map Grid.ofRows
private theorem box27658_10_gram128_run32_eq : (box27658_10_gram128_run0.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290)) = box27658_10_gram128_run32 := by decide +kernel

private def box27658_10_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram128_run32.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840))).map Grid.toRows)
private def box27658_10_gram128_run64 : Option (Grid 12) := box27658_10_gram128_run64Rows.map Grid.ofRows
private theorem box27658_10_gram128_run64_eq : (box27658_10_gram128_run32.bind (run row27658Orientation.signs 32 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840)) = box27658_10_gram128_run64 := by decide +kernel

private def box27658_10_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram128_run64.bind (run row27658Orientation.signs 13 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763))).map Grid.toRows)
private def box27658_10_gram128_run96 : Option (Grid 12) := box27658_10_gram128_run96Rows.map Grid.ofRows
private theorem box27658_10_gram128_run96_eq : (box27658_10_gram128_run64.bind (run row27658Orientation.signs 13 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763)) = box27658_10_gram128_run96 := by decide +kernel

private theorem box27658_10_gram128_run : box27658_10_gram124_right.bind (run row27658Orientation.signs 109 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290927042709740954065bab695b593b0835273905365326132534150414031862182709540b3845273617321735073905376324371827180715071327021707310) = box27658_10_gram128_run96 :=
  run_from_eq row27658Orientation.signs 32 77 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290927042709740954065bab695b593b0835273905365326132534150414031862182709540b3845273617321735073905376324371827180715071327021707310 box27658_10_gram128_run0_eq (run_from_eq row27658Orientation.signs 32 45 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290 box27658_10_gram128_run32_eq (run_from_eq row27658Orientation.signs 32 13 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840 box27658_10_gram128_run64_eq (box27658_10_gram128_run96_eq)))

def box27658_10_gram128 : Tree 12 := .close 109 0xb1868176b6a586a5a87586756175a8b465a3b5938593b683a763a453a3b2b3a2b1a2a352b2818671b49086b9a3b9a4b8b187a296b7a5b2a5b0a5a875a475a175b593b193b083a763a263b352a352a052a321b7909270a9509840a3b9a9b6a296b6a5b2a5b695a2659174b5939053a052a35192709740954065baa9b6b6a5b695a265a165b5939053954065bab6952174b593905365325031b290927042709740954065bab695b593b0835273905365326132534150414031862182709540b3845273617321735073905376324371827180715071327021707310
private theorem box27658_10_gram128_checked : box27658_10_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram128_run (by decide +kernel)

def box27658_10_gram124 : Tree 12 := .split 17 0x954090535341504140319540b1848653425385718471547143718071507132707310 0 7 (107953593982036) box27658_10_gram125 box27658_10_gram128
private theorem box27658_10_gram124_checked : box27658_10_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram123_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram124_run box27658_10_gram124_left_eq box27658_10_gram124_right_eq box27658_10_gram125_checked box27658_10_gram128_checked

private def box27658_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram123_right.bind (run row27658Orientation.signs 24 0x9053b184b193917497409540905395402174905342709540b0834253407153414031b384847154714371507132707310))).map Grid.toRows)
private def box27658_10_gram129_run0 : Option (Grid 12) := box27658_10_gram129_run0Rows.map Grid.ofRows
private theorem box27658_10_gram129_run0_eq : (box27658_10_gram123_right.bind (run row27658Orientation.signs 24 0x9053b184b193917497409540905395402174905342709540b0834253407153414031b384847154714371507132707310)) = box27658_10_gram129_run0 := by decide +kernel

private theorem box27658_10_gram129_run : box27658_10_gram123_right.bind (run row27658Orientation.signs 24 0x9053b184b193917497409540905395402174905342709540b0834253407153414031b384847154714371507132707310) = box27658_10_gram129_run0 :=
  box27658_10_gram129_run0_eq

private def box27658_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram129_run0 0 0 0 7 (107953593982036) false).map Grid.toRows)
private def box27658_10_gram129_left : Option (Grid 12) := box27658_10_gram129_leftRows.map Grid.ofRows
private theorem box27658_10_gram129_left_eq : splitChild? row27658Orientation.signs box27658_10_gram129_run0 0 0 0 7 (107953593982036) false = box27658_10_gram129_left := by decide +kernel

private def box27658_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram129_run0 0 0 0 7 (107953593982036) true).map Grid.toRows)
private def box27658_10_gram129_right : Option (Grid 12) := box27658_10_gram129_rightRows.map Grid.ofRows
private theorem box27658_10_gram129_right_eq : splitChild? row27658Orientation.signs box27658_10_gram129_run0 0 0 0 7 (107953593982036) true = box27658_10_gram129_right := by decide +kernel

private def box27658_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram129_left.bind (run row27658Orientation.signs 32 0x659395636352954065bab6a5b5939053b621b321954065bab296b284b184925390536532847150715341b6218270b5409540b296b284b184b08450748173807392536132b28143718271527142714071b29092703270217097407310))).map Grid.toRows)
private def box27658_10_gram130_run0 : Option (Grid 12) := box27658_10_gram130_run0Rows.map Grid.ofRows
private theorem box27658_10_gram130_run0_eq : (box27658_10_gram129_left.bind (run row27658Orientation.signs 32 0x659395636352954065bab6a5b5939053b621b321954065bab296b284b184925390536532847150715341b6218270b5409540b296b284b184b08450748173807392536132b28143718271527142714071b29092703270217097407310)) = box27658_10_gram130_run0 := by decide +kernel

private def box27658_10_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram130_run0.bind (run row27658Orientation.signs 14 0x659395636352954065bab6a5b5939053b621b321954065bab296b284))).map Grid.toRows)
private def box27658_10_gram130_run32 : Option (Grid 12) := box27658_10_gram130_run32Rows.map Grid.ofRows
private theorem box27658_10_gram130_run32_eq : (box27658_10_gram130_run0.bind (run row27658Orientation.signs 14 0x659395636352954065bab6a5b5939053b621b321954065bab296b284)) = box27658_10_gram130_run32 := by decide +kernel

private theorem box27658_10_gram130_run : box27658_10_gram129_left.bind (run row27658Orientation.signs 46 0x659395636352954065bab6a5b5939053b621b321954065bab296b284b184925390536532847150715341b6218270b5409540b296b284b184b08450748173807392536132b28143718271527142714071b29092703270217097407310) = box27658_10_gram130_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x659395636352954065bab6a5b5939053b621b321954065bab296b284b184925390536532847150715341b6218270b5409540b296b284b184b08450748173807392536132b28143718271527142714071b29092703270217097407310 box27658_10_gram130_run0_eq (box27658_10_gram130_run32_eq)

def box27658_10_gram130 : Tree 12 := .close 46 0x659395636352954065bab6a5b5939053b621b321954065bab296b284b184925390536532847150715341b6218270b5409540b296b284b184b08450748173807392536132b28143718271527142714071b29092703270217097407310
private theorem box27658_10_gram130_checked : box27658_10_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram130_run (by decide +kernel)

private def box27658_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram129_right.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296b695b2849174b5939253905365326132b2818271527142719270217097409540217490535341b290927042709540b384b0845074763243715071407132707310))).map Grid.toRows)
private def box27658_10_gram131_run0 : Option (Grid 12) := box27658_10_gram131_run0Rows.map Grid.ofRows
private theorem box27658_10_gram131_run0_eq : (box27658_10_gram129_right.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296b695b2849174b5939253905365326132b2818271527142719270217097409540217490535341b290927042709540b384b0845074763243715071407132707310)) = box27658_10_gram131_run0 := by decide +kernel

private def box27658_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram131_run0.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296))).map Grid.toRows)
private def box27658_10_gram131_run32 : Option (Grid 12) := box27658_10_gram131_run32Rows.map Grid.ofRows
private theorem box27658_10_gram131_run32_eq : (box27658_10_gram131_run0.bind (run row27658Orientation.signs 32 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296)) = box27658_10_gram131_run32 := by decide +kernel

private theorem box27658_10_gram131_run : box27658_10_gram129_right.bind (run row27658Orientation.signs 64 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296b695b2849174b5939253905365326132b2818271527142719270217097409540217490535341b290927042709540b384b0845074763243715071407132707310) = box27658_10_gram131_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296b695b2849174b5939253905365326132b2818271527142719270217097409540217490535341b290927042709540b384b0845074763243715071407132707310 box27658_10_gram131_run0_eq (box27658_10_gram131_run32_eq)

private def box27658_10_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram131_run32 0 0 1 7 (-83835367165283) false).map Grid.toRows)
private def box27658_10_gram131_left : Option (Grid 12) := box27658_10_gram131_leftRows.map Grid.ofRows
private theorem box27658_10_gram131_left_eq : splitChild? row27658Orientation.signs box27658_10_gram131_run32 0 0 1 7 (-83835367165283) false = box27658_10_gram131_left := by decide +kernel

private def box27658_10_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram131_run32 0 0 1 7 (-83835367165283) true).map Grid.toRows)
private def box27658_10_gram131_right : Option (Grid 12) := box27658_10_gram131_rightRows.map Grid.ofRows
private theorem box27658_10_gram131_right_eq : splitChild? row27658Orientation.signs box27658_10_gram131_run32 0 0 1 7 (-83835367165283) true = box27658_10_gram131_right := by decide +kernel

private def box27658_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram131_left.bind (run row27658Orientation.signs 32 0xb1626152b13265bab5a6b296b6a5b593925365325341b621954065bab296b6a5b384b284b18450749253905361526532613284715471437182715271427150714071b621327021707310))).map Grid.toRows)
private def box27658_10_gram132_run0 : Option (Grid 12) := box27658_10_gram132_run0Rows.map Grid.ofRows
private theorem box27658_10_gram132_run0_eq : (box27658_10_gram131_left.bind (run row27658Orientation.signs 32 0xb1626152b13265bab5a6b296b6a5b593925365325341b621954065bab296b6a5b384b284b18450749253905361526532613284715471437182715271427150714071b621327021707310)) = box27658_10_gram132_run0 := by decide +kernel

private def box27658_10_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram132_run0.bind (run row27658Orientation.signs 5 0xb1626152b13265bab5a6))).map Grid.toRows)
private def box27658_10_gram132_run32 : Option (Grid 12) := box27658_10_gram132_run32Rows.map Grid.ofRows
private theorem box27658_10_gram132_run32_eq : (box27658_10_gram132_run0.bind (run row27658Orientation.signs 5 0xb1626152b13265bab5a6)) = box27658_10_gram132_run32 := by decide +kernel

private theorem box27658_10_gram132_run : box27658_10_gram131_left.bind (run row27658Orientation.signs 37 0xb1626152b13265bab5a6b296b6a5b593925365325341b621954065bab296b6a5b384b284b18450749253905361526532613284715471437182715271427150714071b621327021707310) = box27658_10_gram132_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb1626152b13265bab5a6b296b6a5b593925365325341b621954065bab296b6a5b384b284b18450749253905361526532613284715471437182715271427150714071b621327021707310 box27658_10_gram132_run0_eq (box27658_10_gram132_run32_eq)

def box27658_10_gram132 : Tree 12 := .close 37 0xb1626152b13265bab5a6b296b6a5b593925365325341b621954065bab296b6a5b384b284b18450749253905361526532613284715471437182715271427150714071b621327021707310
private theorem box27658_10_gram132_checked : box27658_10_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram131_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram132_run (by decide +kernel)

private def box27658_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram131_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b59392536152653282715341b621b321b740954065bab296b6a5b284b184b08481738073925390536152763265328471547143718271527150714071b621327021707310))).map Grid.toRows)
private def box27658_10_gram133_run0 : Option (Grid 12) := box27658_10_gram133_run0Rows.map Grid.ofRows
private theorem box27658_10_gram133_run0_eq : (box27658_10_gram131_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b59392536152653282715341b621b321b740954065bab296b6a5b284b184b08481738073925390536152763265328471547143718271527150714071b621327021707310)) = box27658_10_gram133_run0 := by decide +kernel

private def box27658_10_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram133_run0.bind (run row27658Orientation.signs 6 0x21b8b296b176b6a5b5939253))).map Grid.toRows)
private def box27658_10_gram133_run32 : Option (Grid 12) := box27658_10_gram133_run32Rows.map Grid.ofRows
private theorem box27658_10_gram133_run32_eq : (box27658_10_gram133_run0.bind (run row27658Orientation.signs 6 0x21b8b296b176b6a5b5939253)) = box27658_10_gram133_run32 := by decide +kernel

private theorem box27658_10_gram133_run : box27658_10_gram131_right.bind (run row27658Orientation.signs 38 0x21b8b296b176b6a5b59392536152653282715341b621b321b740954065bab296b6a5b284b184b08481738073925390536152763265328471547143718271527150714071b621327021707310) = box27658_10_gram133_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x21b8b296b176b6a5b59392536152653282715341b621b321b740954065bab296b6a5b284b184b08481738073925390536152763265328471547143718271527150714071b621327021707310 box27658_10_gram133_run0_eq (box27658_10_gram133_run32_eq)

def box27658_10_gram133 : Tree 12 := .close 38 0x21b8b296b176b6a5b59392536152653282715341b621b321b740954065bab296b6a5b284b184b08481738073925390536152763265328471547143718271527150714071b621327021707310
private theorem box27658_10_gram133_checked : box27658_10_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram131_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram133_run (by decide +kernel)

def box27658_10_gram131 : Tree 12 := .split 64 0x65bab296b621b296b621b296b193b62192706197b2969174b59392539053b62197409540b296b19392539053b621927095409174b1939053974095406197b296b695b2849174b5939253905365326132b2818271527142719270217097409540217490535341b290927042709540b384b0845074763243715071407132707310 1 7 (-83835367165283) box27658_10_gram132 box27658_10_gram133
private theorem box27658_10_gram131_checked : box27658_10_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram131_run box27658_10_gram131_left_eq box27658_10_gram131_right_eq box27658_10_gram132_checked box27658_10_gram133_checked

def box27658_10_gram129 : Tree 12 := .split 24 0x9053b184b193917497409540905395402174905342709540b0834253407153414031b384847154714371507132707310 0 7 (107953593982036) box27658_10_gram130 box27658_10_gram131
private theorem box27658_10_gram129_checked : box27658_10_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram123_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram129_run box27658_10_gram129_left_eq box27658_10_gram129_right_eq box27658_10_gram130_checked box27658_10_gram131_checked

def box27658_10_gram123 : Tree 12 := .split 5 0x97534350954080715071 1 7 (-86665350417713) box27658_10_gram124 box27658_10_gram129
private theorem box27658_10_gram123_checked : box27658_10_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram115_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram123_run box27658_10_gram123_left_eq box27658_10_gram123_right_eq box27658_10_gram124_checked box27658_10_gram129_checked

def box27658_10_gram115 : Tree 12 := .split 3 0xb38454715071 0 7 (102383735640850) box27658_10_gram116 box27658_10_gram123
theorem box27658_10_gram115_checked : box27658_10_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram114_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram115_run box27658_10_gram115_left_eq box27658_10_gram115_right_eq box27658_10_gram116_checked box27658_10_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
