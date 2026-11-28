module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram16_right.bind (run row27658Orientation.signs 2 0x80717310))).map Grid.toRows)
private def box27658_9_gram30_run0 : Option (Grid 12) := box27658_9_gram30_run0Rows.map Grid.ofRows
private theorem box27658_9_gram30_run0_eq : (box27658_9_gram16_right.bind (run row27658Orientation.signs 2 0x80717310)) = box27658_9_gram30_run0 := by decide +kernel

private theorem box27658_9_gram30_run : box27658_9_gram16_right.bind (run row27658Orientation.signs 2 0x80717310) = box27658_9_gram30_run0 :=
  box27658_9_gram30_run0_eq

private def box27658_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram30_run0 0 0 1 7 (-123126340382749) false).map Grid.toRows)
private def box27658_9_gram30_left : Option (Grid 12) := box27658_9_gram30_leftRows.map Grid.ofRows
private theorem box27658_9_gram30_left_eq : splitChild? row27658Orientation.signs box27658_9_gram30_run0 0 0 1 7 (-123126340382749) false = box27658_9_gram30_left := by decide +kernel

private def box27658_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram30_run0 0 0 1 7 (-123126340382749) true).map Grid.toRows)
private def box27658_9_gram30_right : Option (Grid 12) := box27658_9_gram30_rightRows.map Grid.ofRows
private theorem box27658_9_gram30_right_eq : splitChild? row27658Orientation.signs box27658_9_gram30_run0 0 0 1 7 (-123126340382749) true = box27658_9_gram30_right := by decide +kernel

private def box27658_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram30_left.bind (run row27658Orientation.signs 32 0x65ba639776326397763263977632b59395739073974095406397b3849073763253415041403197404310907340316397b287b74097404310b084b083405140312130b3848073763254714371827132718071507132707310))).map Grid.toRows)
private def box27658_9_gram31_run0 : Option (Grid 12) := box27658_9_gram31_run0Rows.map Grid.ofRows
private theorem box27658_9_gram31_run0_eq : (box27658_9_gram30_left.bind (run row27658Orientation.signs 32 0x65ba639776326397763263977632b59395739073974095406397b3849073763253415041403197404310907340316397b287b74097404310b084b083405140312130b3848073763254714371827132718071507132707310)) = box27658_9_gram31_run0 := by decide +kernel

private def box27658_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram31_run0.bind (run row27658Orientation.signs 12 0x65ba639776326397763263977632b5939573907397409540))).map Grid.toRows)
private def box27658_9_gram31_run32 : Option (Grid 12) := box27658_9_gram31_run32Rows.map Grid.ofRows
private theorem box27658_9_gram31_run32_eq : (box27658_9_gram31_run0.bind (run row27658Orientation.signs 12 0x65ba639776326397763263977632b5939573907397409540)) = box27658_9_gram31_run32 := by decide +kernel

private theorem box27658_9_gram31_run : box27658_9_gram30_left.bind (run row27658Orientation.signs 44 0x65ba639776326397763263977632b59395739073974095406397b3849073763253415041403197404310907340316397b287b74097404310b084b083405140312130b3848073763254714371827132718071507132707310) = box27658_9_gram31_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x65ba639776326397763263977632b59395739073974095406397b3849073763253415041403197404310907340316397b287b74097404310b084b083405140312130b3848073763254714371827132718071507132707310 box27658_9_gram31_run0_eq (box27658_9_gram31_run32_eq)

private def box27658_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram31_run32 0 0 0 7 (74290656390507) false).map Grid.toRows)
private def box27658_9_gram31_left : Option (Grid 12) := box27658_9_gram31_leftRows.map Grid.ofRows
private theorem box27658_9_gram31_left_eq : splitChild? row27658Orientation.signs box27658_9_gram31_run32 0 0 0 7 (74290656390507) false = box27658_9_gram31_left := by decide +kernel

private def box27658_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram31_run32 0 0 0 7 (74290656390507) true).map Grid.toRows)
private def box27658_9_gram31_right : Option (Grid 12) := box27658_9_gram31_rightRows.map Grid.ofRows
private theorem box27658_9_gram31_right_eq : splitChild? row27658Orientation.signs box27658_9_gram31_run32 0 0 0 7 (74290656390507) true = box27658_9_gram31_right := by decide +kernel

private def box27658_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram31_left.bind (run row27658Orientation.signs 32 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170974095402130a3b96397a9b6b6a5b2a5a265a165b384b593b193b08395736573827352739173617390738073507376326132a351534140314370327097407310))).map Grid.toRows)
private def box27658_9_gram32_run0 : Option (Grid 12) := box27658_9_gram32_run0Rows.map Grid.ofRows
private theorem box27658_9_gram32_run0_eq : (box27658_9_gram31_left.bind (run row27658Orientation.signs 32 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170974095402130a3b96397a9b6b6a5b2a5a265a165b384b593b193b08395736573827352739173617390738073507376326132a351534140314370327097407310)) = box27658_9_gram32_run0 := by decide +kernel

private def box27658_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram32_run0.bind (run row27658Orientation.signs 24 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170))).map Grid.toRows)
private def box27658_9_gram32_run32 : Option (Grid 12) := box27658_9_gram32_run32Rows.map Grid.ofRows
private theorem box27658_9_gram32_run32_eq : (box27658_9_gram32_run0.bind (run row27658Orientation.signs 24 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170)) = box27658_9_gram32_run32 := by decide +kernel

private theorem box27658_9_gram32_run : box27658_9_gram31_left.bind (run row27658Orientation.signs 56 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170974095402130a3b96397a9b6b6a5b2a5a265a165b384b593b193b08395736573827352739173617390738073507376326132a351534140314370327097407310) = box27658_9_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170974095402130a3b96397a9b6b6a5b2a5a265a165b384b593b193b08395736573827352739173617390738073507376326132a351534140314370327097407310 box27658_9_gram32_run0_eq (box27658_9_gram32_run32_eq)

def box27658_9_gram32 : Tree 12 := .close 56 0x21bab287a296b7a5a975a175b593b19395739173a763a753b352a3527632b281b261a2615341a321b790437092709170974095402130a3b96397a9b6b6a5b2a5a265a165b384b593b193b08395736573827352739173617390738073507376326132a351534140314370327097407310
private theorem box27658_9_gram32_checked : box27658_9_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram32_run (by decide +kernel)

private def box27658_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram31_right.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_9_gram33_run0 : Option (Grid 12) := box27658_9_gram33_run0Rows.map Grid.ofRows
private theorem box27658_9_gram33_run0_eq : (box27658_9_gram31_right.bind (run row27658Orientation.signs 1 0x3071)) = box27658_9_gram33_run0 := by decide +kernel

private theorem box27658_9_gram33_run : box27658_9_gram31_right.bind (run row27658Orientation.signs 1 0x3071) = box27658_9_gram33_run0 :=
  box27658_9_gram33_run0_eq

def box27658_9_gram33 : Tree 12 := .close 1 0x3071
private theorem box27658_9_gram33_checked : box27658_9_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram33_run (by decide +kernel)

def box27658_9_gram31 : Tree 12 := .split 44 0x65ba639776326397763263977632b59395739073974095406397b3849073763253415041403197404310907340316397b287b74097404310b084b083405140312130b3848073763254714371827132718071507132707310 0 7 (74290656390507) box27658_9_gram32 box27658_9_gram33
private theorem box27658_9_gram31_checked : box27658_9_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram31_run box27658_9_gram31_left_eq box27658_9_gram31_right_eq box27658_9_gram32_checked box27658_9_gram33_checked

private def box27658_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram30_right.bind (run row27658Orientation.signs 6 0xb08350414031547143714370))).map Grid.toRows)
private def box27658_9_gram34_run0 : Option (Grid 12) := box27658_9_gram34_run0Rows.map Grid.ofRows
private theorem box27658_9_gram34_run0_eq : (box27658_9_gram30_right.bind (run row27658Orientation.signs 6 0xb08350414031547143714370)) = box27658_9_gram34_run0 := by decide +kernel

private theorem box27658_9_gram34_run : box27658_9_gram30_right.bind (run row27658Orientation.signs 6 0xb08350414031547143714370) = box27658_9_gram34_run0 :=
  box27658_9_gram34_run0_eq

private def box27658_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram34_run0 0 0 0 7 (74290656390507) false).map Grid.toRows)
private def box27658_9_gram34_left : Option (Grid 12) := box27658_9_gram34_leftRows.map Grid.ofRows
private theorem box27658_9_gram34_left_eq : splitChild? row27658Orientation.signs box27658_9_gram34_run0 0 0 0 7 (74290656390507) false = box27658_9_gram34_left := by decide +kernel

private def box27658_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram34_run0 0 0 0 7 (74290656390507) true).map Grid.toRows)
private def box27658_9_gram34_right : Option (Grid 12) := box27658_9_gram34_rightRows.map Grid.ofRows
private theorem box27658_9_gram34_right_eq : splitChild? row27658Orientation.signs box27658_9_gram34_run0 0 0 0 7 (74290656390507) true = box27658_9_gram34_right := by decide +kernel

private def box27658_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram34_left.bind (run row27658Orientation.signs 14 0x9740907397404051b29092702130b084907380735071327097407310))).map Grid.toRows)
private def box27658_9_gram35_run0 : Option (Grid 12) := box27658_9_gram35_run0Rows.map Grid.ofRows
private theorem box27658_9_gram35_run0_eq : (box27658_9_gram34_left.bind (run row27658Orientation.signs 14 0x9740907397404051b29092702130b084907380735071327097407310)) = box27658_9_gram35_run0 := by decide +kernel

private theorem box27658_9_gram35_run : box27658_9_gram34_left.bind (run row27658Orientation.signs 14 0x9740907397404051b29092702130b084907380735071327097407310) = box27658_9_gram35_run0 :=
  box27658_9_gram35_run0_eq

private def box27658_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram35_run0 0 0 1 7 (-118999348877352) false).map Grid.toRows)
private def box27658_9_gram35_left : Option (Grid 12) := box27658_9_gram35_leftRows.map Grid.ofRows
private theorem box27658_9_gram35_left_eq : splitChild? row27658Orientation.signs box27658_9_gram35_run0 0 0 1 7 (-118999348877352) false = box27658_9_gram35_left := by decide +kernel

private def box27658_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram35_run0 0 0 1 7 (-118999348877352) true).map Grid.toRows)
private def box27658_9_gram35_right : Option (Grid 12) := box27658_9_gram35_rightRows.map Grid.ofRows
private theorem box27658_9_gram35_right_eq : splitChild? row27658Orientation.signs box27658_9_gram35_run0 0 0 1 7 (-118999348877352) true = box27658_9_gram35_right := by decide +kernel

private def box27658_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram35_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b9a2969073a952b352b2a5b593a263a352b281a32197409540a3b9a296a3514051534140319270a9509540a175b384b19391739073a05254714371827152715071327021707310))).map Grid.toRows)
private def box27658_9_gram36_run0 : Option (Grid 12) := box27658_9_gram36_run0Rows.map Grid.ofRows
private theorem box27658_9_gram36_run0_eq : (box27658_9_gram35_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b9a2969073a952b352b2a5b593a263a352b281a32197409540a3b9a296a3514051534140319270a9509540a175b384b19391739073a05254714371827152715071327021707310)) = box27658_9_gram36_run0 := by decide +kernel

private def box27658_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram36_run0.bind (run row27658Orientation.signs 11 0x926565a3a3526532927097409540a3b9a2969073a952))).map Grid.toRows)
private def box27658_9_gram36_run32 : Option (Grid 12) := box27658_9_gram36_run32Rows.map Grid.ofRows
private theorem box27658_9_gram36_run32_eq : (box27658_9_gram36_run0.bind (run row27658Orientation.signs 11 0x926565a3a3526532927097409540a3b9a2969073a952)) = box27658_9_gram36_run32 := by decide +kernel

private theorem box27658_9_gram36_run : box27658_9_gram35_left.bind (run row27658Orientation.signs 43 0x926565a3a3526532927097409540a3b9a2969073a952b352b2a5b593a263a352b281a32197409540a3b9a296a3514051534140319270a9509540a175b384b19391739073a05254714371827152715071327021707310) = box27658_9_gram36_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x926565a3a3526532927097409540a3b9a2969073a952b352b2a5b593a263a352b281a32197409540a3b9a296a3514051534140319270a9509540a175b384b19391739073a05254714371827152715071327021707310 box27658_9_gram36_run0_eq (box27658_9_gram36_run32_eq)

def box27658_9_gram36 : Tree 12 := .close 43 0x926565a3a3526532927097409540a3b9a2969073a952b352b2a5b593a263a352b281a32197409540a3b9a296a3514051534140319270a9509540a175b384b19391739073a05254714371827152715071327021707310
private theorem box27658_9_gram36_checked : box27658_9_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram36_run (by decide +kernel)

private def box27658_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram35_right.bind (run row27658Orientation.signs 32 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a05298409740a2969073a95298709270a95097409540a296b08490739253425140515341a950a45097409540b38490738073a05254714371527150714071327021707310))).map Grid.toRows)
private def box27658_9_gram37_run0 : Option (Grid 12) := box27658_9_gram37_run0Rows.map Grid.ofRows
private theorem box27658_9_gram37_run0_eq : (box27658_9_gram35_right.bind (run row27658Orientation.signs 32 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a05298409740a2969073a95298709270a95097409540a296b08490739253425140515341a950a45097409540b38490738073a05254714371527150714071327021707310)) = box27658_9_gram37_run0 := by decide +kernel

private def box27658_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram37_run0.bind (run row27658Orientation.signs 23 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a0529840))).map Grid.toRows)
private def box27658_9_gram37_run32 : Option (Grid 12) := box27658_9_gram37_run32Rows.map Grid.ofRows
private theorem box27658_9_gram37_run32_eq : (box27658_9_gram37_run0.bind (run row27658Orientation.signs 23 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a0529840)) = box27658_9_gram37_run32 := by decide +kernel

private theorem box27658_9_gram37_run : box27658_9_gram35_right.bind (run row27658Orientation.signs 55 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a05298409740a2969073a95298709270a95097409540a296b08490739253425140515341a950a45097409540b38490738073a05254714371527150714071327021707310) = box27658_9_gram37_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a05298409740a2969073a95298709270a95097409540a296b08490739253425140515341a950a45097409540b38490738073a05254714371527150714071327021707310 box27658_9_gram37_run0_eq (box27658_9_gram37_run32_eq)

def box27658_9_gram37 : Tree 12 := .close 55 0xa387a7967695a8b465a3a953a753a453a3527632b490a450a8b9a3b9a296b0a5a0b4b5939073a952a452a05298409740a2969073a95298709270a95097409540a296b08490739253425140515341a950a45097409540b38490738073a05254714371527150714071327021707310
private theorem box27658_9_gram37_checked : box27658_9_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram37_run (by decide +kernel)

def box27658_9_gram35 : Tree 12 := .split 14 0x9740907397404051b29092702130b084907380735071327097407310 1 7 (-118999348877352) box27658_9_gram36 box27658_9_gram37
private theorem box27658_9_gram35_checked : box27658_9_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram35_run box27658_9_gram35_left_eq box27658_9_gram35_right_eq box27658_9_gram36_checked box27658_9_gram37_checked

private def box27658_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram34_right.bind (run row27658Orientation.signs 32 0x639776326397b296b6a5657376326397763265ba6397b593b19376329740954063979073974091739073a0527632405153414031b290927097402130b384b08482735273617390738073507343715071534140314370327097407310))).map Grid.toRows)
private def box27658_9_gram38_run0 : Option (Grid 12) := box27658_9_gram38_run0Rows.map Grid.ofRows
private theorem box27658_9_gram38_run0_eq : (box27658_9_gram34_right.bind (run row27658Orientation.signs 32 0x639776326397b296b6a5657376326397763265ba6397b593b19376329740954063979073974091739073a0527632405153414031b290927097402130b384b08482735273617390738073507343715071534140314370327097407310)) = box27658_9_gram38_run0 := by decide +kernel

private def box27658_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram38_run0.bind (run row27658Orientation.signs 14 0x639776326397b296b6a5657376326397763265ba6397b593b1937632))).map Grid.toRows)
private def box27658_9_gram38_run32 : Option (Grid 12) := box27658_9_gram38_run32Rows.map Grid.ofRows
private theorem box27658_9_gram38_run32_eq : (box27658_9_gram38_run0.bind (run row27658Orientation.signs 14 0x639776326397b296b6a5657376326397763265ba6397b593b1937632)) = box27658_9_gram38_run32 := by decide +kernel

private theorem box27658_9_gram38_run : box27658_9_gram34_right.bind (run row27658Orientation.signs 46 0x639776326397b296b6a5657376326397763265ba6397b593b19376329740954063979073974091739073a0527632405153414031b290927097402130b384b08482735273617390738073507343715071534140314370327097407310) = box27658_9_gram38_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x639776326397b296b6a5657376326397763265ba6397b593b19376329740954063979073974091739073a0527632405153414031b290927097402130b384b08482735273617390738073507343715071534140314370327097407310 box27658_9_gram38_run0_eq (box27658_9_gram38_run32_eq)

private def box27658_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram38_run32 0 0 1 7 (-118999348877352) false).map Grid.toRows)
private def box27658_9_gram38_left : Option (Grid 12) := box27658_9_gram38_leftRows.map Grid.ofRows
private theorem box27658_9_gram38_left_eq : splitChild? row27658Orientation.signs box27658_9_gram38_run32 0 0 1 7 (-118999348877352) false = box27658_9_gram38_left := by decide +kernel

private def box27658_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram38_run32 0 0 1 7 (-118999348877352) true).map Grid.toRows)
private def box27658_9_gram38_right : Option (Grid 12) := box27658_9_gram38_rightRows.map Grid.ofRows
private theorem box27658_9_gram38_right_eq : splitChild? row27658Orientation.signs box27658_9_gram38_run32 0 0 1 7 (-118999348877352) true = box27658_9_gram38_right := by decide +kernel

private def box27658_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram38_left.bind (run row27658Orientation.signs 32 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b96397a9b6b6a5a265a165b384b084b593b193b0839573657382735273917361739073807350737632613254714371827180715071407153414031437032707310))).map Grid.toRows)
private def box27658_9_gram39_run0 : Option (Grid 12) := box27658_9_gram39_run0Rows.map Grid.ofRows
private theorem box27658_9_gram39_run0_eq : (box27658_9_gram38_left.bind (run row27658Orientation.signs 32 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b96397a9b6b6a5a265a165b384b084b593b193b0839573657382735273917361739073807350737632613254714371827180715071407153414031437032707310)) = box27658_9_gram39_run0 := by decide +kernel

private def box27658_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram39_run0.bind (run row27658Orientation.signs 30 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b9))).map Grid.toRows)
private def box27658_9_gram39_run32 : Option (Grid 12) := box27658_9_gram39_run32Rows.map Grid.ofRows
private theorem box27658_9_gram39_run32_eq : (box27658_9_gram39_run0.bind (run row27658Orientation.signs 30 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b9)) = box27658_9_gram39_run32 := by decide +kernel

private theorem box27658_9_gram39_run : box27658_9_gram38_left.bind (run row27658Orientation.signs 62 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b96397a9b6b6a5a265a165b384b084b593b193b0839573657382735273917361739073807350737632613254714371827180715071407153414031437032707310) = box27658_9_gram39_run32 :=
  run_from_eq row27658Orientation.signs 32 30 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b96397a9b6b6a5a265a165b384b084b593b193b0839573657382735273917361739073807350737632613254714371827180715071407153414031437032707310 box27658_9_gram39_run0_eq (box27658_9_gram39_run32_eq)

def box27658_9_gram39 : Tree 12 := .close 62 0x20a5a075a765a265a0b465a3b08365735273a0735073a763a753a453b352a3527632b532b281b261a261405153414031a321b490a4502130a3b9a0b96397a9b6b6a5a265a165b384b084b593b193b0839573657382735273917361739073807350737632613254714371827180715071407153414031437032707310
private theorem box27658_9_gram39_checked : box27658_9_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram39_run (by decide +kernel)

private def box27658_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram38_right.bind (run row27658Orientation.signs 32 0x926565a3a3b9a9b6b6a5a365b593b352a352b261b621a32192709740954065bab296a296b6a5b593b1936573527392539053a351405153414031b621a9509540b384b19391736132b2815471437150712170))).map Grid.toRows)
private def box27658_9_gram40_run0 : Option (Grid 12) := box27658_9_gram40_run0Rows.map Grid.ofRows
private theorem box27658_9_gram40_run0_eq : (box27658_9_gram38_right.bind (run row27658Orientation.signs 32 0x926565a3a3b9a9b6b6a5a365b593b352a352b261b621a32192709740954065bab296a296b6a5b593b1936573527392539053a351405153414031b621a9509540b384b19391736132b2815471437150712170)) = box27658_9_gram40_run0 := by decide +kernel

private def box27658_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram40_run0.bind (run row27658Orientation.signs 9 0x926565a3a3b9a9b6b6a5a365b593b352a352))).map Grid.toRows)
private def box27658_9_gram40_run32 : Option (Grid 12) := box27658_9_gram40_run32Rows.map Grid.ofRows
private theorem box27658_9_gram40_run32_eq : (box27658_9_gram40_run0.bind (run row27658Orientation.signs 9 0x926565a3a3b9a9b6b6a5a365b593b352a352)) = box27658_9_gram40_run32 := by decide +kernel

private theorem box27658_9_gram40_run : box27658_9_gram38_right.bind (run row27658Orientation.signs 41 0x926565a3a3b9a9b6b6a5a365b593b352a352b261b621a32192709740954065bab296a296b6a5b593b1936573527392539053a351405153414031b621a9509540b384b19391736132b2815471437150712170) = box27658_9_gram40_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x926565a3a3b9a9b6b6a5a365b593b352a352b261b621a32192709740954065bab296a296b6a5b593b1936573527392539053a351405153414031b621a9509540b384b19391736132b2815471437150712170 box27658_9_gram40_run0_eq (box27658_9_gram40_run32_eq)

def box27658_9_gram40 : Tree 12 := .close 41 0x926565a3a3b9a9b6b6a5a365b593b352a352b261b621a32192709740954065bab296a296b6a5b593b1936573527392539053a351405153414031b621a9509540b384b19391736132b2815471437150712170
private theorem box27658_9_gram40_checked : box27658_9_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram40_run (by decide +kernel)

def box27658_9_gram38 : Tree 12 := .split 46 0x639776326397b296b6a5657376326397763265ba6397b593b19376329740954063979073974091739073a0527632405153414031b290927097402130b384b08482735273617390738073507343715071534140314370327097407310 1 7 (-118999348877352) box27658_9_gram39 box27658_9_gram40
private theorem box27658_9_gram38_checked : box27658_9_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram38_run box27658_9_gram38_left_eq box27658_9_gram38_right_eq box27658_9_gram39_checked box27658_9_gram40_checked

def box27658_9_gram34 : Tree 12 := .split 6 0xb08350414031547143714370 0 7 (74290656390507) box27658_9_gram35 box27658_9_gram38
private theorem box27658_9_gram34_checked : box27658_9_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram34_run box27658_9_gram34_left_eq box27658_9_gram34_right_eq box27658_9_gram35_checked box27658_9_gram38_checked

def box27658_9_gram30 : Tree 12 := .split 2 0x80717310 1 7 (-123126340382749) box27658_9_gram31 box27658_9_gram34
theorem box27658_9_gram30_checked : box27658_9_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram30_run box27658_9_gram30_left_eq box27658_9_gram30_right_eq box27658_9_gram31_checked box27658_9_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
