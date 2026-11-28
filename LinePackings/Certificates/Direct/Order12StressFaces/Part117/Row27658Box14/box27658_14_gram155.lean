module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram143_right.bind (run row27658Orientation.signs 2 0x32707310))).map Grid.toRows)
private def box27658_14_gram155_run0 : Option (Grid 12) := box27658_14_gram155_run0Rows.map Grid.ofRows
private theorem box27658_14_gram155_run0_eq : (box27658_14_gram143_right.bind (run row27658Orientation.signs 2 0x32707310)) = box27658_14_gram155_run0 := by decide +kernel

private theorem box27658_14_gram155_run : box27658_14_gram143_right.bind (run row27658Orientation.signs 2 0x32707310) = box27658_14_gram155_run0 :=
  box27658_14_gram155_run0_eq

private def box27658_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram155_run0 0 0 1 7 (-87925384735308) false).map Grid.toRows)
private def box27658_14_gram155_left : Option (Grid 12) := box27658_14_gram155_leftRows.map Grid.ofRows
private theorem box27658_14_gram155_left_eq : splitChild? row27658Orientation.signs box27658_14_gram155_run0 0 0 1 7 (-87925384735308) false = box27658_14_gram155_left := by decide +kernel

private def box27658_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram155_run0 0 0 1 7 (-87925384735308) true).map Grid.toRows)
private def box27658_14_gram155_right : Option (Grid 12) := box27658_14_gram155_rightRows.map Grid.ofRows
private theorem box27658_14_gram155_right_eq : splitChild? row27658Orientation.signs box27658_14_gram155_run0 0 0 1 7 (-87925384735308) true = box27658_14_gram155_right := by decide +kernel

private def box27658_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram155_left.bind (run row27658Orientation.signs 14 0xb2909540b08392535341423140319540b38454714371507121707310))).map Grid.toRows)
private def box27658_14_gram156_run0 : Option (Grid 12) := box27658_14_gram156_run0Rows.map Grid.ofRows
private theorem box27658_14_gram156_run0_eq : (box27658_14_gram155_left.bind (run row27658Orientation.signs 14 0xb2909540b08392535341423140319540b38454714371507121707310)) = box27658_14_gram156_run0 := by decide +kernel

private theorem box27658_14_gram156_run : box27658_14_gram155_left.bind (run row27658Orientation.signs 14 0xb2909540b08392535341423140319540b38454714371507121707310) = box27658_14_gram156_run0 :=
  box27658_14_gram156_run0_eq

private def box27658_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram156_run0 0 0 0 7 (108571306327939) false).map Grid.toRows)
private def box27658_14_gram156_left : Option (Grid 12) := box27658_14_gram156_leftRows.map Grid.ofRows
private theorem box27658_14_gram156_left_eq : splitChild? row27658Orientation.signs box27658_14_gram156_run0 0 0 0 7 (108571306327939) false = box27658_14_gram156_left := by decide +kernel

private def box27658_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram156_run0 0 0 0 7 (108571306327939) true).map Grid.toRows)
private def box27658_14_gram156_right : Option (Grid 12) := box27658_14_gram156_rightRows.map Grid.ofRows
private theorem box27658_14_gram156_right_eq : splitChild? row27658Orientation.signs box27658_14_gram156_run0 0 0 0 7 (108571306327939) true = box27658_14_gram156_right := by decide +kernel

private def box27658_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram156_left.bind (run row27658Orientation.signs 9 0x974090539540527390534031437132707310))).map Grid.toRows)
private def box27658_14_gram157_run0 : Option (Grid 12) := box27658_14_gram157_run0Rows.map Grid.ofRows
private theorem box27658_14_gram157_run0_eq : (box27658_14_gram156_left.bind (run row27658Orientation.signs 9 0x974090539540527390534031437132707310)) = box27658_14_gram157_run0 := by decide +kernel

private theorem box27658_14_gram157_run : box27658_14_gram156_left.bind (run row27658Orientation.signs 9 0x974090539540527390534031437132707310) = box27658_14_gram157_run0 :=
  box27658_14_gram157_run0_eq

private def box27658_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram157_run0 0 0 1 7 (-90613885756972) false).map Grid.toRows)
private def box27658_14_gram157_left : Option (Grid 12) := box27658_14_gram157_leftRows.map Grid.ofRows
private theorem box27658_14_gram157_left_eq : splitChild? row27658Orientation.signs box27658_14_gram157_run0 0 0 1 7 (-90613885756972) false = box27658_14_gram157_left := by decide +kernel

private def box27658_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram157_run0 0 0 1 7 (-90613885756972) true).map Grid.toRows)
private def box27658_14_gram157_right : Option (Grid 12) := box27658_14_gram157_rightRows.map Grid.ofRows
private theorem box27658_14_gram157_right_eq : splitChild? row27658Orientation.signs box27658_14_gram157_run0 0 0 1 7 (-90613885756972) true = box27658_14_gram157_right := by decide +kernel

private def box27658_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram157_left.bind (run row27658Orientation.signs 30 0x9563635265bab5a6b6a5b6956395b593954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_14_gram158_run0 : Option (Grid 12) := box27658_14_gram158_run0Rows.map Grid.ofRows
private theorem box27658_14_gram158_run0_eq : (box27658_14_gram157_left.bind (run row27658Orientation.signs 30 0x9563635265bab5a6b6a5b6956395b593954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310)) = box27658_14_gram158_run0 := by decide +kernel

private theorem box27658_14_gram158_run : box27658_14_gram157_left.bind (run row27658Orientation.signs 30 0x9563635265bab5a6b6a5b6956395b593954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310) = box27658_14_gram158_run0 :=
  box27658_14_gram158_run0_eq

def box27658_14_gram158 : Tree 12 := .close 30 0x9563635265bab5a6b6a5b6956395b593954065bab6a5b695b5936573527390535341504140319540b384507390537632547143715071407132707310
private theorem box27658_14_gram158_checked : box27658_14_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram157_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram158_run (by decide +kernel)

private def box27658_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram157_right.bind (run row27658Orientation.signs 32 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b19392539053615265326132b2818271527121709740954065bab69591742174b593b1939053653253415041427097409540b3849174507490535471437150714071))).map Grid.toRows)
private def box27658_14_gram159_run0 : Option (Grid 12) := box27658_14_gram159_run0Rows.map Grid.ofRows
private theorem box27658_14_gram159_run0_eq : (box27658_14_gram157_right.bind (run row27658Orientation.signs 32 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b19392539053615265326132b2818271527121709740954065bab69591742174b593b1939053653253415041427097409540b3849174507490535471437150714071)) = box27658_14_gram159_run0 := by decide +kernel

private def box27658_14_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram159_run0.bind (run row27658Orientation.signs 27 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b193))).map Grid.toRows)
private def box27658_14_gram159_run32 : Option (Grid 12) := box27658_14_gram159_run32Rows.map Grid.ofRows
private theorem box27658_14_gram159_run32_eq : (box27658_14_gram159_run0.bind (run row27658Orientation.signs 27 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b193)) = box27658_14_gram159_run32 := by decide +kernel

private theorem box27658_14_gram159_run : box27658_14_gram157_right.bind (run row27658Orientation.signs 59 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b19392539053615265326132b2818271527121709740954065bab69591742174b593b1939053653253415041427097409540b3849174507490535471437150714071) = box27658_14_gram159_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b19392539053615265326132b2818271527121709740954065bab69591742174b593b1939053653253415041427097409540b3849174507490535471437150714071 box27658_14_gram159_run0_eq (box27658_14_gram159_run32_eq)

def box27658_14_gram159 : Tree 12 := .close 59 0x96539562635265bab5a6b6a563956532b62165bab296b6a563959265b593b1936152b281b621954065bab296b6a5b6959174b593b19392539053615265326132b2818271527121709740954065bab69591742174b593b1939053653253415041427097409540b3849174507490535471437150714071
private theorem box27658_14_gram159_checked : box27658_14_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram159_run (by decide +kernel)

def box27658_14_gram157 : Tree 12 := .split 9 0x974090539540527390534031437132707310 1 7 (-90613885756972) box27658_14_gram158 box27658_14_gram159
private theorem box27658_14_gram157_checked : box27658_14_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram156_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram157_run box27658_14_gram157_left_eq box27658_14_gram157_right_eq box27658_14_gram158_checked box27658_14_gram159_checked

private def box27658_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram156_right.bind (run row27658Orientation.signs 30 0x659395636352954065bab5a6b6a5b695b5939053954065bab695b5936573527390535341504140319540b38450739053763243715071407132707310))).map Grid.toRows)
private def box27658_14_gram160_run0 : Option (Grid 12) := box27658_14_gram160_run0Rows.map Grid.ofRows
private theorem box27658_14_gram160_run0_eq : (box27658_14_gram156_right.bind (run row27658Orientation.signs 30 0x659395636352954065bab5a6b6a5b695b5939053954065bab695b5936573527390535341504140319540b38450739053763243715071407132707310)) = box27658_14_gram160_run0 := by decide +kernel

private theorem box27658_14_gram160_run : box27658_14_gram156_right.bind (run row27658Orientation.signs 30 0x659395636352954065bab5a6b6a5b695b5939053954065bab695b5936573527390535341504140319540b38450739053763243715071407132707310) = box27658_14_gram160_run0 :=
  box27658_14_gram160_run0_eq

def box27658_14_gram160 : Tree 12 := .close 30 0x659395636352954065bab5a6b6a5b695b5939053954065bab695b5936573527390535341504140319540b38450739053763243715071407132707310
private theorem box27658_14_gram160_checked : box27658_14_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram156_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram160_run (by decide +kernel)

def box27658_14_gram156 : Tree 12 := .split 14 0xb2909540b08392535341423140319540b38454714371507121707310 0 7 (108571306327939) box27658_14_gram157 box27658_14_gram160
private theorem box27658_14_gram156_checked : box27658_14_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram155_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram156_run box27658_14_gram156_left_eq box27658_14_gram156_right_eq box27658_14_gram157_checked box27658_14_gram160_checked

private def box27658_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram155_right.bind (run row27658Orientation.signs 6 0x85414031b384425354714371))).map Grid.toRows)
private def box27658_14_gram161_run0 : Option (Grid 12) := box27658_14_gram161_run0Rows.map Grid.ofRows
private theorem box27658_14_gram161_run0_eq : (box27658_14_gram155_right.bind (run row27658Orientation.signs 6 0x85414031b384425354714371)) = box27658_14_gram161_run0 := by decide +kernel

private theorem box27658_14_gram161_run : box27658_14_gram155_right.bind (run row27658Orientation.signs 6 0x85414031b384425354714371) = box27658_14_gram161_run0 :=
  box27658_14_gram161_run0_eq

private def box27658_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram161_run0 0 0 0 7 (108571306327939) false).map Grid.toRows)
private def box27658_14_gram161_left : Option (Grid 12) := box27658_14_gram161_leftRows.map Grid.ofRows
private theorem box27658_14_gram161_left_eq : splitChild? row27658Orientation.signs box27658_14_gram161_run0 0 0 0 7 (108571306327939) false = box27658_14_gram161_left := by decide +kernel

private def box27658_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram161_run0 0 0 0 7 (108571306327939) true).map Grid.toRows)
private def box27658_14_gram161_right : Option (Grid 12) := box27658_14_gram161_rightRows.map Grid.ofRows
private theorem box27658_14_gram161_right_eq : splitChild? row27658Orientation.signs box27658_14_gram161_run0 0 0 0 7 (108571306327939) true = box27658_14_gram161_right := by decide +kernel

private def box27658_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram161_left.bind (run row27658Orientation.signs 32 0xb296b281b621b296b193b2819174b19397409540925390539540905395409053613282715271507153412170954091402130b3845074b28382734371407132707310))).map Grid.toRows)
private def box27658_14_gram162_run0 : Option (Grid 12) := box27658_14_gram162_run0Rows.map Grid.ofRows
private theorem box27658_14_gram162_run0_eq : (box27658_14_gram161_left.bind (run row27658Orientation.signs 32 0xb296b281b621b296b193b2819174b19397409540925390539540905395409053613282715271507153412170954091402130b3845074b28382734371407132707310)) = box27658_14_gram162_run0 := by decide +kernel

private def box27658_14_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram162_run0.bind (run row27658Orientation.signs 1 0xb296))).map Grid.toRows)
private def box27658_14_gram162_run32 : Option (Grid 12) := box27658_14_gram162_run32Rows.map Grid.ofRows
private theorem box27658_14_gram162_run32_eq : (box27658_14_gram162_run0.bind (run row27658Orientation.signs 1 0xb296)) = box27658_14_gram162_run32 := by decide +kernel

private theorem box27658_14_gram162_run : box27658_14_gram161_left.bind (run row27658Orientation.signs 33 0xb296b281b621b296b193b2819174b19397409540925390539540905395409053613282715271507153412170954091402130b3845074b28382734371407132707310) = box27658_14_gram162_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xb296b281b621b296b193b2819174b19397409540925390539540905395409053613282715271507153412170954091402130b3845074b28382734371407132707310 box27658_14_gram162_run0_eq (box27658_14_gram162_run32_eq)

private def box27658_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram162_run32 0 0 1 7 (-85236883713645) false).map Grid.toRows)
private def box27658_14_gram162_left : Option (Grid 12) := box27658_14_gram162_leftRows.map Grid.ofRows
private theorem box27658_14_gram162_left_eq : splitChild? row27658Orientation.signs box27658_14_gram162_run32 0 0 1 7 (-85236883713645) false = box27658_14_gram162_left := by decide +kernel

private def box27658_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram162_run32 0 0 1 7 (-85236883713645) true).map Grid.toRows)
private def box27658_14_gram162_right : Option (Grid 12) := box27658_14_gram162_rightRows.map Grid.ofRows
private theorem box27658_14_gram162_right_eq : splitChild? row27658Orientation.signs box27658_14_gram162_run32 0 0 1 7 (-85236883713645) true = box27658_14_gram162_right := by decide +kernel

private def box27658_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram162_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296b6959174b593b193b083925390536532534197409540b384b284b184b08491748073905376326132847154714371827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_14_gram163_run0 : Option (Grid 12) := box27658_14_gram163_run0Rows.map Grid.ofRows
private theorem box27658_14_gram163_run0_eq : (box27658_14_gram162_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296b6959174b593b193b083925390536532534197409540b384b284b184b08491748073905376326132847154714371827152714271807150714071327021707310)) = box27658_14_gram163_run0 := by decide +kernel

private def box27658_14_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram163_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296))).map Grid.toRows)
private def box27658_14_gram163_run32 : Option (Grid 12) := box27658_14_gram163_run32Rows.map Grid.ofRows
private theorem box27658_14_gram163_run32_eq : (box27658_14_gram163_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296)) = box27658_14_gram163_run32 := by decide +kernel

private def box27658_14_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram163_run32.bind (run row27658Orientation.signs 9 0xb186b176b6a5617586b4b5936493b6837653))).map Grid.toRows)
private def box27658_14_gram163_run64 : Option (Grid 12) := box27658_14_gram163_run64Rows.map Grid.ofRows
private theorem box27658_14_gram163_run64_eq : (box27658_14_gram163_run32.bind (run row27658Orientation.signs 9 0xb186b176b6a5617586b4b5936493b6837653)) = box27658_14_gram163_run64 := by decide +kernel

private theorem box27658_14_gram163_run : box27658_14_gram162_left.bind (run row27658Orientation.signs 73 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296b6959174b593b193b083925390536532534197409540b384b284b184b08491748073905376326132847154714371827152714271807150714071327021707310) = box27658_14_gram163_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296b6959174b593b193b083925390536532534197409540b384b284b184b08491748073905376326132847154714371827152714271807150714071327021707310 box27658_14_gram163_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296 box27658_14_gram163_run32_eq (box27658_14_gram163_run64_eq))

def box27658_14_gram163 : Tree 12 := .close 73 0xb186b176b6a5617586b4b5936493b683765364929562635276326532613286b18621b321b4906450954065ba86b9b296b6a5639560959265b593b1939253905361526052b6219870b740954065ba6197b296b6959174b593b193b083925390536532534197409540b384b284b184b08491748073905376326132847154714371827152714271807150714071327021707310
private theorem box27658_14_gram163_checked : box27658_14_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram163_run (by decide +kernel)

private def box27658_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram162_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b193925390536532847182715341b62198709840974095409140b296b384b284b184b19382738173807392539053763261328471547143715271427150714071b6213270917021707310))).map Grid.toRows)
private def box27658_14_gram164_run0 : Option (Grid 12) := box27658_14_gram164_run0Rows.map Grid.ofRows
private theorem box27658_14_gram164_run0_eq : (box27658_14_gram162_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b193925390536532847182715341b62198709840974095409140b296b384b284b184b19382738173807392539053763261328471547143715271427150714071b6213270917021707310)) = box27658_14_gram164_run0 := by decide +kernel

private def box27658_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram164_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b1939253905365328471))).map Grid.toRows)
private def box27658_14_gram164_run32 : Option (Grid 12) := box27658_14_gram164_run32Rows.map Grid.ofRows
private theorem box27658_14_gram164_run32_eq : (box27658_14_gram164_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b1939253905365328471)) = box27658_14_gram164_run32 := by decide +kernel

private theorem box27658_14_gram164_run : box27658_14_gram162_right.bind (run row27658Orientation.signs 54 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b193925390536532847182715341b62198709840974095409140b296b384b284b184b19382738173807392539053763261328471547143715271427150714071b6213270917021707310) = box27658_14_gram164_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b193925390536532847182715341b62198709840974095409140b296b384b284b184b19382738173807392539053763261328471547143715271427150714071b6213270917021707310 box27658_14_gram164_run0_eq (box27658_14_gram164_run32_eq)

def box27658_14_gram164 : Tree 12 := .close 54 0x21b8b296b6a59265b593b6838673925363528621b321954065ba86b9b296b184b593b193925390536532847182715341b62198709840974095409140b296b384b284b184b19382738173807392539053763261328471547143715271427150714071b6213270917021707310
private theorem box27658_14_gram164_checked : box27658_14_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram164_run (by decide +kernel)

def box27658_14_gram162 : Tree 12 := .split 33 0xb296b281b621b296b193b2819174b19397409540925390539540905395409053613282715271507153412170954091402130b3845074b28382734371407132707310 1 7 (-85236883713645) box27658_14_gram163 box27658_14_gram164
private theorem box27658_14_gram162_checked : box27658_14_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram161_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram162_run box27658_14_gram162_left_eq box27658_14_gram162_right_eq box27658_14_gram163_checked box27658_14_gram164_checked

private def box27658_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram161_right.bind (run row27658Orientation.signs 9 0x954090535341403195404371807150717310))).map Grid.toRows)
private def box27658_14_gram165_run0 : Option (Grid 12) := box27658_14_gram165_run0Rows.map Grid.ofRows
private theorem box27658_14_gram165_run0_eq : (box27658_14_gram161_right.bind (run row27658Orientation.signs 9 0x954090535341403195404371807150717310)) = box27658_14_gram165_run0 := by decide +kernel

private theorem box27658_14_gram165_run : box27658_14_gram161_right.bind (run row27658Orientation.signs 9 0x954090535341403195404371807150717310) = box27658_14_gram165_run0 :=
  box27658_14_gram165_run0_eq

private def box27658_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram165_run0 0 0 1 7 (-85236883713645) false).map Grid.toRows)
private def box27658_14_gram165_left : Option (Grid 12) := box27658_14_gram165_leftRows.map Grid.ofRows
private theorem box27658_14_gram165_left_eq : splitChild? row27658Orientation.signs box27658_14_gram165_run0 0 0 1 7 (-85236883713645) false = box27658_14_gram165_left := by decide +kernel

private def box27658_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram165_run0 0 0 1 7 (-85236883713645) true).map Grid.toRows)
private def box27658_14_gram165_right : Option (Grid 12) := box27658_14_gram165_rightRows.map Grid.ofRows
private theorem box27658_14_gram165_right_eq : splitChild? row27658Orientation.signs box27658_14_gram165_run0 0 0 1 7 (-85236883713645) true = box27658_14_gram165_right := by decide +kernel

private def box27658_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram165_left.bind (run row27658Orientation.signs 32 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740954065bab695b084b593b08365735273905353415041423140319540b384b1848673617350739053763285718471547143718271807150714071327021707310))).map Grid.toRows)
private def box27658_14_gram166_run0 : Option (Grid 12) := box27658_14_gram166_run0Rows.map Grid.ofRows
private theorem box27658_14_gram166_run0_eq : (box27658_14_gram165_left.bind (run row27658Orientation.signs 32 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740954065bab695b084b593b08365735273905353415041423140319540b384b1848673617350739053763285718471547143718271807150714071327021707310)) = box27658_14_gram166_run0 := by decide +kernel

private def box27658_14_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram166_run0.bind (run row27658Orientation.signs 32 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740))).map Grid.toRows)
private def box27658_14_gram166_run32 : Option (Grid 12) := box27658_14_gram166_run32Rows.map Grid.ofRows
private theorem box27658_14_gram166_run32_eq : (box27658_14_gram166_run0.bind (run row27658Orientation.signs 32 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740)) = box27658_14_gram166_run32 := by decide +kernel

private def box27658_14_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram166_run32.bind (run row27658Orientation.signs 13 0x106360726352765165bab5a663956175b6846492763265326132))).map Grid.toRows)
private def box27658_14_gram166_run64 : Option (Grid 12) := box27658_14_gram166_run64Rows.map Grid.ofRows
private theorem box27658_14_gram166_run64_eq : (box27658_14_gram166_run32.bind (run row27658Orientation.signs 13 0x106360726352765165bab5a663956175b6846492763265326132)) = box27658_14_gram166_run64 := by decide +kernel

private theorem box27658_14_gram166_run : box27658_14_gram165_left.bind (run row27658Orientation.signs 77 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740954065bab695b084b593b08365735273905353415041423140319540b384b1848673617350739053763285718471547143718271807150714071327021707310) = box27658_14_gram166_run64 :=
  run_from_eq row27658Orientation.signs 32 45 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740954065bab695b084b593b08365735273905353415041423140319540b384b1848673617350739053763285718471547143718271807150714071327021707310 box27658_14_gram166_run0_eq (run_from_eq row27658Orientation.signs 32 13 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740 box27658_14_gram166_run32_eq (box27658_14_gram166_run64_eq))

def box27658_14_gram166 : Tree 12 := .close 77 0x106360726352765165bab5a663956175b684649276326532613286b1867164518621b49092709740954065ba86b9b6a5b695639561759265b593b193985390536132954065bab69591742174b593905365325031427098409740954065bab695b084b593b08365735273905353415041423140319540b384b1848673617350739053763285718471547143718271807150714071327021707310
private theorem box27658_14_gram166_checked : box27658_14_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram165_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram166_run (by decide +kernel)

private def box27658_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram165_right.bind (run row27658Orientation.signs 32 0x65bab296b6959174b593954065bab695b1939253905397409540b59390536532527195402174905353415041427095409140b384b184857184715471437150714071327021707310))).map Grid.toRows)
private def box27658_14_gram167_run0 : Option (Grid 12) := box27658_14_gram167_run0Rows.map Grid.ofRows
private theorem box27658_14_gram167_run0_eq : (box27658_14_gram165_right.bind (run row27658Orientation.signs 32 0x65bab296b6959174b593954065bab695b1939253905397409540b59390536532527195402174905353415041427095409140b384b184857184715471437150714071327021707310)) = box27658_14_gram167_run0 := by decide +kernel

private def box27658_14_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram167_run0.bind (run row27658Orientation.signs 4 0x65bab296b6959174))).map Grid.toRows)
private def box27658_14_gram167_run32 : Option (Grid 12) := box27658_14_gram167_run32Rows.map Grid.ofRows
private theorem box27658_14_gram167_run32_eq : (box27658_14_gram167_run0.bind (run row27658Orientation.signs 4 0x65bab296b6959174)) = box27658_14_gram167_run32 := by decide +kernel

private theorem box27658_14_gram167_run : box27658_14_gram165_right.bind (run row27658Orientation.signs 36 0x65bab296b6959174b593954065bab695b1939253905397409540b59390536532527195402174905353415041427095409140b384b184857184715471437150714071327021707310) = box27658_14_gram167_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x65bab296b6959174b593954065bab695b1939253905397409540b59390536532527195402174905353415041427095409140b384b184857184715471437150714071327021707310 box27658_14_gram167_run0_eq (box27658_14_gram167_run32_eq)

private def box27658_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram167_run32 0 0 0 7 (111231071130247) false).map Grid.toRows)
private def box27658_14_gram167_left : Option (Grid 12) := box27658_14_gram167_leftRows.map Grid.ofRows
private theorem box27658_14_gram167_left_eq : splitChild? row27658Orientation.signs box27658_14_gram167_run32 0 0 0 7 (111231071130247) false = box27658_14_gram167_left := by decide +kernel

private def box27658_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram167_run32 0 0 0 7 (111231071130247) true).map Grid.toRows)
private def box27658_14_gram167_right : Option (Grid 12) := box27658_14_gram167_rightRows.map Grid.ofRows
private theorem box27658_14_gram167_right_eq : splitChild? row27658Orientation.signs box27658_14_gram167_run32 0 0 0 7 (111231071130247) true = box27658_14_gram167_right := by decide +kernel

private def box27658_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram167_left.bind (run row27658Orientation.signs 15 0x81b2b1a2a152b132b2818271b2a5a265b193817365325271327021707310))).map Grid.toRows)
private def box27658_14_gram168_run0 : Option (Grid 12) := box27658_14_gram168_run0Rows.map Grid.ofRows
private theorem box27658_14_gram168_run0_eq : (box27658_14_gram167_left.bind (run row27658Orientation.signs 15 0x81b2b1a2a152b132b2818271b2a5a265b193817365325271327021707310)) = box27658_14_gram168_run0 := by decide +kernel

private theorem box27658_14_gram168_run : box27658_14_gram167_left.bind (run row27658Orientation.signs 15 0x81b2b1a2a152b132b2818271b2a5a265b193817365325271327021707310) = box27658_14_gram168_run0 :=
  box27658_14_gram168_run0_eq

def box27658_14_gram168 : Tree 12 := .close 15 0x81b2b1a2a152b132b2818271b2a5a265b193817365325271327021707310
private theorem box27658_14_gram168_checked : box27658_14_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram167_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram168_run (by decide +kernel)

private def box27658_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram167_right.bind (run row27658Orientation.signs 32 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452b3526352a0526052a4518621954065ba86b9b5a6b6a5b2a5b695a265a165b2849253a1526152763265326132b281827152714271507140719870327021707310))).map Grid.toRows)
private def box27658_14_gram169_run0 : Option (Grid 12) := box27658_14_gram169_run0Rows.map Grid.ofRows
private theorem box27658_14_gram169_run0_eq : (box27658_14_gram167_right.bind (run row27658Orientation.signs 32 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452b3526352a0526052a4518621954065ba86b9b5a6b6a5b2a5b695a265a165b2849253a1526152763265326132b281827152714271507140719870327021707310)) = box27658_14_gram169_run0 := by decide +kernel

private def box27658_14_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram169_run0.bind (run row27658Orientation.signs 18 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452))).map Grid.toRows)
private def box27658_14_gram169_run32 : Option (Grid 12) := box27658_14_gram169_run32Rows.map Grid.ofRows
private theorem box27658_14_gram169_run32_eq : (box27658_14_gram169_run0.bind (run row27658Orientation.signs 18 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452)) = box27658_14_gram169_run32 := by decide +kernel

private theorem box27658_14_gram169_run : box27658_14_gram167_right.bind (run row27658Orientation.signs 50 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452b3526352a0526052a4518621954065ba86b9b5a6b6a5b2a5b695a265a165b2849253a1526152763265326132b281827152714271507140719870327021707310) = box27658_14_gram169_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452b3526352a0526052a4518621954065ba86b9b5a6b6a5b2a5b695a265a165b2849253a1526152763265326132b281827152714271507140719870327021707310 box27658_14_gram169_run0_eq (box27658_14_gram169_run32_eq)

def box27658_14_gram169 : Tree 12 := .close 50 0xb086807686b5b6a5b0a56095a065a0b4b064b5936493b683b0836053b5a29562a4526452b3526352a0526052a4518621954065ba86b9b5a6b6a5b2a5b695a265a165b2849253a1526152763265326132b281827152714271507140719870327021707310
private theorem box27658_14_gram169_checked : box27658_14_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram169_run (by decide +kernel)

def box27658_14_gram167 : Tree 12 := .split 36 0x65bab296b6959174b593954065bab695b1939253905397409540b59390536532527195402174905353415041427095409140b384b184857184715471437150714071327021707310 0 7 (111231071130247) box27658_14_gram168 box27658_14_gram169
private theorem box27658_14_gram167_checked : box27658_14_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram165_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram167_run box27658_14_gram167_left_eq box27658_14_gram167_right_eq box27658_14_gram168_checked box27658_14_gram169_checked

def box27658_14_gram165 : Tree 12 := .split 9 0x954090535341403195404371807150717310 1 7 (-85236883713645) box27658_14_gram166 box27658_14_gram167
private theorem box27658_14_gram165_checked : box27658_14_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram161_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram165_run box27658_14_gram165_left_eq box27658_14_gram165_right_eq box27658_14_gram166_checked box27658_14_gram167_checked

def box27658_14_gram161 : Tree 12 := .split 6 0x85414031b384425354714371 0 7 (108571306327939) box27658_14_gram162 box27658_14_gram165
private theorem box27658_14_gram161_checked : box27658_14_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram161_run box27658_14_gram161_left_eq box27658_14_gram161_right_eq box27658_14_gram162_checked box27658_14_gram165_checked

def box27658_14_gram155 : Tree 12 := .split 2 0x32707310 1 7 (-87925384735308) box27658_14_gram156 box27658_14_gram161
theorem box27658_14_gram155_checked : box27658_14_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram143_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram155_run box27658_14_gram155_left_eq box27658_14_gram155_right_eq box27658_14_gram156_checked box27658_14_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
