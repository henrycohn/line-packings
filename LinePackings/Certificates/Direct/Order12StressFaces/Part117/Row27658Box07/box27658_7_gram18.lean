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
private def box27658_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471))).map Grid.toRows)
private def box27658_7_gram18_run0 : Option (Grid 12) := box27658_7_gram18_run0Rows.map Grid.ofRows
private theorem box27658_7_gram18_run0_eq : (box27658_7_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471)) = box27658_7_gram18_run0 := by decide +kernel

private theorem box27658_7_gram18_run : box27658_7_gram10_right.bind (run row27658Orientation.signs 4 0xb384a45143505471) = box27658_7_gram18_run0 :=
  box27658_7_gram18_run0_eq

private def box27658_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram18_run0 0 0 0 7 (66359315458076) false).map Grid.toRows)
private def box27658_7_gram18_left : Option (Grid 12) := box27658_7_gram18_leftRows.map Grid.ofRows
private theorem box27658_7_gram18_left_eq : splitChild? row27658Orientation.signs box27658_7_gram18_run0 0 0 0 7 (66359315458076) false = box27658_7_gram18_left := by decide +kernel

private def box27658_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram18_run0 0 0 0 7 (66359315458076) true).map Grid.toRows)
private def box27658_7_gram18_right : Option (Grid 12) := box27658_7_gram18_rightRows.map Grid.ofRows
private theorem box27658_7_gram18_right_eq : splitChild? row27658Orientation.signs box27658_7_gram18_run0 0 0 0 7 (66359315458076) true = box27658_7_gram18_right := by decide +kernel

private def box27658_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram18_left.bind (run row27658Orientation.signs 12 0x2130321050738653534143502130b0838073507332707310))).map Grid.toRows)
private def box27658_7_gram19_run0 : Option (Grid 12) := box27658_7_gram19_run0Rows.map Grid.ofRows
private theorem box27658_7_gram19_run0_eq : (box27658_7_gram18_left.bind (run row27658Orientation.signs 12 0x2130321050738653534143502130b0838073507332707310)) = box27658_7_gram19_run0 := by decide +kernel

private theorem box27658_7_gram19_run : box27658_7_gram18_left.bind (run row27658Orientation.signs 12 0x2130321050738653534143502130b0838073507332707310) = box27658_7_gram19_run0 :=
  box27658_7_gram19_run0_eq

private def box27658_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram19_run0 0 0 1 7 (-121586124374482) false).map Grid.toRows)
private def box27658_7_gram19_left : Option (Grid 12) := box27658_7_gram19_leftRows.map Grid.ofRows
private theorem box27658_7_gram19_left_eq : splitChild? row27658Orientation.signs box27658_7_gram19_run0 0 0 1 7 (-121586124374482) false = box27658_7_gram19_left := by decide +kernel

private def box27658_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram19_run0 0 0 1 7 (-121586124374482) true).map Grid.toRows)
private def box27658_7_gram19_right : Option (Grid 12) := box27658_7_gram19_rightRows.map Grid.ofRows
private theorem box27658_7_gram19_right_eq : splitChild? row27658Orientation.signs box27658_7_gram19_run0 0 0 1 7 (-121586124374482) true = box27658_7_gram19_right := by decide +kernel

private def box27658_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram19_left.bind (run row27658Orientation.signs 24 0xb184b193907391529270917097409540b384b08490734051435097403210547182715271807150714071502121707310))).map Grid.toRows)
private def box27658_7_gram20_run0 : Option (Grid 12) := box27658_7_gram20_run0Rows.map Grid.ofRows
private theorem box27658_7_gram20_run0_eq : (box27658_7_gram19_left.bind (run row27658Orientation.signs 24 0xb184b193907391529270917097409540b384b08490734051435097403210547182715271807150714071502121707310)) = box27658_7_gram20_run0 := by decide +kernel

private theorem box27658_7_gram20_run : box27658_7_gram19_left.bind (run row27658Orientation.signs 24 0xb184b193907391529270917097409540b384b08490734051435097403210547182715271807150714071502121707310) = box27658_7_gram20_run0 :=
  box27658_7_gram20_run0_eq

private def box27658_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram20_run0 0 0 0 7 (58823863127193) false).map Grid.toRows)
private def box27658_7_gram20_left : Option (Grid 12) := box27658_7_gram20_leftRows.map Grid.ofRows
private theorem box27658_7_gram20_left_eq : splitChild? row27658Orientation.signs box27658_7_gram20_run0 0 0 0 7 (58823863127193) false = box27658_7_gram20_left := by decide +kernel

private def box27658_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram20_run0 0 0 0 7 (58823863127193) true).map Grid.toRows)
private def box27658_7_gram20_right : Option (Grid 12) := box27658_7_gram20_rightRows.map Grid.ofRows
private theorem box27658_7_gram20_right_eq : splitChild? row27658Orientation.signs box27658_7_gram20_run0 0 0 0 7 (58823863127193) true = box27658_7_gram20_right := by decide +kernel

private def box27658_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram20_left.bind (run row27658Orientation.signs 32 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296a0b4b384b084b593907376324051b6219270a950a4504350974095405310321090738073a0526132b28152715071407140515021b29092703270217097407310))).map Grid.toRows)
private def box27658_7_gram21_run0 : Option (Grid 12) := box27658_7_gram21_run0Rows.map Grid.ofRows
private theorem box27658_7_gram21_run0_eq : (box27658_7_gram20_left.bind (run row27658Orientation.signs 32 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296a0b4b384b084b593907376324051b6219270a950a4504350974095405310321090738073a0526132b28152715071407140515021b29092703270217097407310)) = box27658_7_gram21_run0 := by decide +kernel

private def box27658_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram21_run0.bind (run row27658Orientation.signs 32 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296))).map Grid.toRows)
private def box27658_7_gram21_run32 : Option (Grid 12) := box27658_7_gram21_run32Rows.map Grid.ofRows
private theorem box27658_7_gram21_run32_eq : (box27658_7_gram21_run0.bind (run row27658Orientation.signs 32 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296)) = box27658_7_gram21_run32 := by decide +kernel

private def box27658_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram21_run32.bind (run row27658Orientation.signs 18 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a821))).map Grid.toRows)
private def box27658_7_gram21_run64 : Option (Grid 12) := box27658_7_gram21_run64Rows.map Grid.ofRows
private theorem box27658_7_gram21_run64_eq : (box27658_7_gram21_run32.bind (run row27658Orientation.signs 18 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a821)) = box27658_7_gram21_run64 := by decide +kernel

private theorem box27658_7_gram21_run : box27658_7_gram20_left.bind (run row27658Orientation.signs 82 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296a0b4b384b084b593907376324051b6219270a950a4504350974095405310321090738073a0526132b28152715071407140515021b29092703270217097407310) = box27658_7_gram21_run64 :=
  run_from_eq row27658Orientation.signs 32 50 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296a0b4b384b084b593907376324051b6219270a950a4504350974095405310321090738073a0526132b28152715071407140515021b29092703270217097407310 box27658_7_gram21_run0_eq (run_from_eq row27658Orientation.signs 32 18 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296 box27658_7_gram21_run32_eq (box27658_7_gram21_run64_eq))

def box27658_7_gram21 : Tree 12 := .close 82 0xa53232a1a261a23161a8a387a7967695a175a8b465a3a753a952a352615276326132a8218621a450954065baa8b9a3b96397a796a496a296a0b4b59390736453a952a152a05276326132b6219870847043709270a45098409740954065ba6397b296a296a0b4b384b084b593907376324051b6219270a950a4504350974095405310321090738073a0526132b28152715071407140515021b29092703270217097407310
private theorem box27658_7_gram21_checked : box27658_7_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram21_run (by decide +kernel)

private def box27658_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram20_right.bind (run row27658Orientation.signs 14 0xa2969270a9509073974095409073a0525021b2909270217097407310))).map Grid.toRows)
private def box27658_7_gram22_run0 : Option (Grid 12) := box27658_7_gram22_run0Rows.map Grid.ofRows
private theorem box27658_7_gram22_run0_eq : (box27658_7_gram20_right.bind (run row27658Orientation.signs 14 0xa2969270a9509073974095409073a0525021b2909270217097407310)) = box27658_7_gram22_run0 := by decide +kernel

private theorem box27658_7_gram22_run : box27658_7_gram20_right.bind (run row27658Orientation.signs 14 0xa2969270a9509073974095409073a0525021b2909270217097407310) = box27658_7_gram22_run0 :=
  box27658_7_gram22_run0_eq

private def box27658_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram22_run0 0 0 1 7 (-125406693595034) false).map Grid.toRows)
private def box27658_7_gram22_left : Option (Grid 12) := box27658_7_gram22_leftRows.map Grid.ofRows
private theorem box27658_7_gram22_left_eq : splitChild? row27658Orientation.signs box27658_7_gram22_run0 0 0 1 7 (-125406693595034) false = box27658_7_gram22_left := by decide +kernel

private def box27658_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram22_run0 0 0 1 7 (-125406693595034) true).map Grid.toRows)
private def box27658_7_gram22_right : Option (Grid 12) := box27658_7_gram22_rightRows.map Grid.ofRows
private theorem box27658_7_gram22_right_eq : splitChild? row27658Orientation.signs box27658_7_gram22_run0 0 0 1 7 (-125406693595034) true = box27658_7_gram22_right := by decide +kernel

private def box27658_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram22_left.bind (run row27658Orientation.signs 30 0x926565a3a3526532927097409540a3b96397a29690737632405153419270a950974095406397b3849073a05276325471437152715071327021707310))).map Grid.toRows)
private def box27658_7_gram23_run0 : Option (Grid 12) := box27658_7_gram23_run0Rows.map Grid.ofRows
private theorem box27658_7_gram23_run0_eq : (box27658_7_gram22_left.bind (run row27658Orientation.signs 30 0x926565a3a3526532927097409540a3b96397a29690737632405153419270a950974095406397b3849073a05276325471437152715071327021707310)) = box27658_7_gram23_run0 := by decide +kernel

private theorem box27658_7_gram23_run : box27658_7_gram22_left.bind (run row27658Orientation.signs 30 0x926565a3a3526532927097409540a3b96397a29690737632405153419270a950974095406397b3849073a05276325471437152715071327021707310) = box27658_7_gram23_run0 :=
  box27658_7_gram23_run0_eq

def box27658_7_gram23 : Tree 12 := .close 30 0x926565a3a3526532927097409540a3b96397a29690737632405153419270a950974095406397b3849073a05276325471437152715071327021707310
private theorem box27658_7_gram23_checked : box27658_7_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram23_run (by decide +kernel)

private def box27658_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram22_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397a296b2a5b593b1939073a952b352b15291527632b28140515341927097409540b2a5b59395739073547143715271507140714051534143703270917021707310))).map Grid.toRows)
private def box27658_7_gram24_run0 : Option (Grid 12) := box27658_7_gram24_run0Rows.map Grid.ofRows
private theorem box27658_7_gram24_run0_eq : (box27658_7_gram22_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397a296b2a5b593b1939073a952b352b15291527632b28140515341927097409540b2a5b59395739073547143715271507140714051534143703270917021707310)) = box27658_7_gram24_run0 := by decide +kernel

private def box27658_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram24_run0.bind (run row27658Orientation.signs 15 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397))).map Grid.toRows)
private def box27658_7_gram24_run32 : Option (Grid 12) := box27658_7_gram24_run32Rows.map Grid.ofRows
private theorem box27658_7_gram24_run32_eq : (box27658_7_gram24_run0.bind (run row27658Orientation.signs 15 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397)) = box27658_7_gram24_run32 := by decide +kernel

private theorem box27658_7_gram24_run : box27658_7_gram22_right.bind (run row27658Orientation.signs 47 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397a296b2a5b593b1939073a952b352b15291527632b28140515341927097409540b2a5b59395739073547143715271507140714051534143703270917021707310) = box27658_7_gram24_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397a296b2a5b593b1939073a952b352b15291527632b28140515341927097409540b2a5b59395739073547143715271507140714051534143703270917021707310 box27658_7_gram24_run0_eq (box27658_7_gram24_run32_eq)

def box27658_7_gram24 : Tree 12 := .close 47 0x21b8b2a5b593a263b1a2b352a352b152a152b281534143709540a3b96397a296b2a5b593b1939073a952b352b15291527632b28140515341927097409540b2a5b59395739073547143715271507140714051534143703270917021707310
private theorem box27658_7_gram24_checked : box27658_7_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram24_run (by decide +kernel)

def box27658_7_gram22 : Tree 12 := .split 14 0xa2969270a9509073974095409073a0525021b2909270217097407310 1 7 (-125406693595034) box27658_7_gram23 box27658_7_gram24
private theorem box27658_7_gram22_checked : box27658_7_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram22_run box27658_7_gram22_left_eq box27658_7_gram22_right_eq box27658_7_gram23_checked box27658_7_gram24_checked

def box27658_7_gram20 : Tree 12 := .split 24 0xb184b193907391529270917097409540b384b08490734051435097403210547182715271807150714071502121707310 0 7 (58823863127193) box27658_7_gram21 box27658_7_gram22
private theorem box27658_7_gram20_checked : box27658_7_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram20_run box27658_7_gram20_left_eq box27658_7_gram20_right_eq box27658_7_gram21_checked box27658_7_gram22_checked

private def box27658_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram19_right.bind (run row27658Orientation.signs 18 0xa950a4509540905395409053857140518541954053103210a05254715071407150212170))).map Grid.toRows)
private def box27658_7_gram25_run0 : Option (Grid 12) := box27658_7_gram25_run0Rows.map Grid.ofRows
private theorem box27658_7_gram25_run0_eq : (box27658_7_gram19_right.bind (run row27658Orientation.signs 18 0xa950a4509540905395409053857140518541954053103210a05254715071407150212170)) = box27658_7_gram25_run0 := by decide +kernel

private theorem box27658_7_gram25_run : box27658_7_gram19_right.bind (run row27658Orientation.signs 18 0xa950a4509540905395409053857140518541954053103210a05254715071407150212170) = box27658_7_gram25_run0 :=
  box27658_7_gram25_run0_eq

private def box27658_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram25_run0 0 0 0 7 (58823863127193) false).map Grid.toRows)
private def box27658_7_gram25_left : Option (Grid 12) := box27658_7_gram25_leftRows.map Grid.ofRows
private theorem box27658_7_gram25_left_eq : splitChild? row27658Orientation.signs box27658_7_gram25_run0 0 0 0 7 (58823863127193) false = box27658_7_gram25_left := by decide +kernel

private def box27658_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram25_run0 0 0 0 7 (58823863127193) true).map Grid.toRows)
private def box27658_7_gram25_right : Option (Grid 12) := box27658_7_gram25_rightRows.map Grid.ofRows
private theorem box27658_7_gram25_right_eq : splitChild? row27658Orientation.signs box27658_7_gram25_run0 0 0 0 7 (58823863127193) true = box27658_7_gram25_right := by decide +kernel

private def box27658_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram25_left.bind (run row27658Orientation.signs 30 0xa875a8b4a763a3527632a32185708470a450a350a250a150213052103210a3976397a296a0b4b0848573927380737632507132702170735097407310))).map Grid.toRows)
private def box27658_7_gram26_run0 : Option (Grid 12) := box27658_7_gram26_run0Rows.map Grid.ofRows
private theorem box27658_7_gram26_run0_eq : (box27658_7_gram25_left.bind (run row27658Orientation.signs 30 0xa875a8b4a763a3527632a32185708470a450a350a250a150213052103210a3976397a296a0b4b0848573927380737632507132702170735097407310)) = box27658_7_gram26_run0 := by decide +kernel

private theorem box27658_7_gram26_run : box27658_7_gram25_left.bind (run row27658Orientation.signs 30 0xa875a8b4a763a3527632a32185708470a450a350a250a150213052103210a3976397a296a0b4b0848573927380737632507132702170735097407310) = box27658_7_gram26_run0 :=
  box27658_7_gram26_run0_eq

def box27658_7_gram26 : Tree 12 := .close 30 0xa875a8b4a763a3527632a32185708470a450a350a250a150213052103210a3976397a296a0b4b0848573927380737632507132702170735097407310
private theorem box27658_7_gram26_checked : box27658_7_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram26_run (by decide +kernel)

private def box27658_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram25_right.bind (run row27658Orientation.signs 32 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296a0b4b0848193a152763298708470927082709170a950a4509840974095403210a296a0b4b0849073807361325271807153415021437092703270217097407310))).map Grid.toRows)
private def box27658_7_gram27_run0 : Option (Grid 12) := box27658_7_gram27_run0Rows.map Grid.ofRows
private theorem box27658_7_gram27_run0_eq : (box27658_7_gram25_right.bind (run row27658Orientation.signs 32 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296a0b4b0848193a152763298708470927082709170a950a4509840974095403210a296a0b4b0849073807361325271807153415021437092703270217097407310)) = box27658_7_gram27_run0 := by decide +kernel

private def box27658_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram27_run0.bind (run row27658Orientation.signs 17 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296))).map Grid.toRows)
private def box27658_7_gram27_run32 : Option (Grid 12) := box27658_7_gram27_run32Rows.map Grid.ofRows
private theorem box27658_7_gram27_run32_eq : (box27658_7_gram27_run0.bind (run row27658Orientation.signs 17 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296)) = box27658_7_gram27_run32 := by decide +kernel

private theorem box27658_7_gram27_run : box27658_7_gram25_right.bind (run row27658Orientation.signs 49 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296a0b4b0848193a152763298708470927082709170a950a4509840974095403210a296a0b4b0849073807361325271807153415021437092703270217097407310) = box27658_7_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296a0b4b0848193a152763298708470927082709170a950a4509840974095403210a296a0b4b0849073807361325271807153415021437092703270217097407310 box27658_7_gram27_run0_eq (box27658_7_gram27_run32_eq)

def box27658_7_gram27 : Tree 12 := .close 49 0x53a6a38686a56395a8b465a3a352653285718621a321a450a350a8b9a3976397a296a0b4b0848193a152763298708470927082709170a950a4509840974095403210a296a0b4b0849073807361325271807153415021437092703270217097407310
private theorem box27658_7_gram27_checked : box27658_7_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram27_run (by decide +kernel)

def box27658_7_gram25 : Tree 12 := .split 18 0xa950a4509540905395409053857140518541954053103210a05254715071407150212170 0 7 (58823863127193) box27658_7_gram26 box27658_7_gram27
private theorem box27658_7_gram25_checked : box27658_7_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram25_run box27658_7_gram25_left_eq box27658_7_gram25_right_eq box27658_7_gram26_checked box27658_7_gram27_checked

def box27658_7_gram19 : Tree 12 := .split 12 0x2130321050738653534143502130b0838073507332707310 1 7 (-121586124374482) box27658_7_gram20 box27658_7_gram25
private theorem box27658_7_gram19_checked : box27658_7_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram19_run box27658_7_gram19_left_eq box27658_7_gram19_right_eq box27658_7_gram20_checked box27658_7_gram25_checked

private def box27658_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram18_right.bind (run row27658Orientation.signs 2 0xb0838071))).map Grid.toRows)
private def box27658_7_gram28_run0 : Option (Grid 12) := box27658_7_gram28_run0Rows.map Grid.ofRows
private theorem box27658_7_gram28_run0_eq : (box27658_7_gram18_right.bind (run row27658Orientation.signs 2 0xb0838071)) = box27658_7_gram28_run0 := by decide +kernel

private theorem box27658_7_gram28_run : box27658_7_gram18_right.bind (run row27658Orientation.signs 2 0xb0838071) = box27658_7_gram28_run0 :=
  box27658_7_gram28_run0_eq

private def box27658_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram28_run0 0 0 1 7 (-121586124374482) false).map Grid.toRows)
private def box27658_7_gram28_left : Option (Grid 12) := box27658_7_gram28_leftRows.map Grid.ofRows
private theorem box27658_7_gram28_left_eq : splitChild? row27658Orientation.signs box27658_7_gram28_run0 0 0 1 7 (-121586124374482) false = box27658_7_gram28_left := by decide +kernel

private def box27658_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram28_run0 0 0 1 7 (-121586124374482) true).map Grid.toRows)
private def box27658_7_gram28_right : Option (Grid 12) := box27658_7_gram28_rightRows.map Grid.ofRows
private theorem box27658_7_gram28_right_eq : splitChild? row27658Orientation.signs box27658_7_gram28_run0 0 0 1 7 (-121586124374482) true = box27658_7_gram28_right := by decide +kernel

private def box27658_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram28_left.bind (run row27658Orientation.signs 21 0x65bab384b59395404310b384907353415041403197404310907340514031a17595735471437150717310))).map Grid.toRows)
private def box27658_7_gram29_run0 : Option (Grid 12) := box27658_7_gram29_run0Rows.map Grid.ofRows
private theorem box27658_7_gram29_run0_eq : (box27658_7_gram28_left.bind (run row27658Orientation.signs 21 0x65bab384b59395404310b384907353415041403197404310907340514031a17595735471437150717310)) = box27658_7_gram29_run0 := by decide +kernel

private theorem box27658_7_gram29_run : box27658_7_gram28_left.bind (run row27658Orientation.signs 21 0x65bab384b59395404310b384907353415041403197404310907340514031a17595735471437150717310) = box27658_7_gram29_run0 :=
  box27658_7_gram29_run0_eq

private def box27658_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram29_run0 0 0 0 7 (73894767788959) false).map Grid.toRows)
private def box27658_7_gram29_left : Option (Grid 12) := box27658_7_gram29_leftRows.map Grid.ofRows
private theorem box27658_7_gram29_left_eq : splitChild? row27658Orientation.signs box27658_7_gram29_run0 0 0 0 7 (73894767788959) false = box27658_7_gram29_left := by decide +kernel

private def box27658_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram29_run0 0 0 0 7 (73894767788959) true).map Grid.toRows)
private def box27658_7_gram29_right : Option (Grid 12) := box27658_7_gram29_rightRows.map Grid.ofRows
private theorem box27658_7_gram29_right_eq : splitChild? row27658Orientation.signs box27658_7_gram29_run0 0 0 0 7 (73894767788959) true = box27658_7_gram29_right := by decide +kernel

private def box27658_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram29_left.bind (run row27658Orientation.signs 32 0x716565a36573a35276326132a3b96397a296a975a9739573a763a753a3527632a321a3b96397a296a35153419270a950974095402130b3845273617390735073a05276324371534140314370327097407310))).map Grid.toRows)
private def box27658_7_gram30_run0 : Option (Grid 12) := box27658_7_gram30_run0Rows.map Grid.ofRows
private theorem box27658_7_gram30_run0_eq : (box27658_7_gram29_left.bind (run row27658Orientation.signs 32 0x716565a36573a35276326132a3b96397a296a975a9739573a763a753a3527632a321a3b96397a296a35153419270a950974095402130b3845273617390735073a05276324371534140314370327097407310)) = box27658_7_gram30_run0 := by decide +kernel

private def box27658_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram30_run0.bind (run row27658Orientation.signs 9 0x716565a36573a35276326132a3b96397a296))).map Grid.toRows)
private def box27658_7_gram30_run32 : Option (Grid 12) := box27658_7_gram30_run32Rows.map Grid.ofRows
private theorem box27658_7_gram30_run32_eq : (box27658_7_gram30_run0.bind (run row27658Orientation.signs 9 0x716565a36573a35276326132a3b96397a296)) = box27658_7_gram30_run32 := by decide +kernel

private theorem box27658_7_gram30_run : box27658_7_gram29_left.bind (run row27658Orientation.signs 41 0x716565a36573a35276326132a3b96397a296a975a9739573a763a753a3527632a321a3b96397a296a35153419270a950974095402130b3845273617390735073a05276324371534140314370327097407310) = box27658_7_gram30_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x716565a36573a35276326132a3b96397a296a975a9739573a763a753a3527632a321a3b96397a296a35153419270a950974095402130b3845273617390735073a05276324371534140314370327097407310 box27658_7_gram30_run0_eq (box27658_7_gram30_run32_eq)

def box27658_7_gram30 : Tree 12 := .close 41 0x716565a36573a35276326132a3b96397a296a975a9739573a763a753a3527632a321a3b96397a296a35153419270a950974095402130b3845273617390735073a05276324371534140314370327097407310
private theorem box27658_7_gram30_checked : box27658_7_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram30_run (by decide +kernel)

private def box27658_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram29_right.bind (run row27658Orientation.signs 26 0x65a36573a3527632a2615341a3b96397a9b6b6a5a165b384b5939573657352736173217376324371a35153414370327097407310))).map Grid.toRows)
private def box27658_7_gram31_run0 : Option (Grid 12) := box27658_7_gram31_run0Rows.map Grid.ofRows
private theorem box27658_7_gram31_run0_eq : (box27658_7_gram29_right.bind (run row27658Orientation.signs 26 0x65a36573a3527632a2615341a3b96397a9b6b6a5a165b384b5939573657352736173217376324371a35153414370327097407310)) = box27658_7_gram31_run0 := by decide +kernel

private theorem box27658_7_gram31_run : box27658_7_gram29_right.bind (run row27658Orientation.signs 26 0x65a36573a3527632a2615341a3b96397a9b6b6a5a165b384b5939573657352736173217376324371a35153414370327097407310) = box27658_7_gram31_run0 :=
  box27658_7_gram31_run0_eq

def box27658_7_gram31 : Tree 12 := .close 26 0x65a36573a3527632a2615341a3b96397a9b6b6a5a165b384b5939573657352736173217376324371a35153414370327097407310
private theorem box27658_7_gram31_checked : box27658_7_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram31_run (by decide +kernel)

def box27658_7_gram29 : Tree 12 := .split 21 0x65bab384b59395404310b384907353415041403197404310907340514031a17595735471437150717310 0 7 (73894767788959) box27658_7_gram30 box27658_7_gram31
private theorem box27658_7_gram29_checked : box27658_7_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram29_run box27658_7_gram29_left_eq box27658_7_gram29_right_eq box27658_7_gram30_checked box27658_7_gram31_checked

private def box27658_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram28_right.bind (run row27658Orientation.signs 3 0x504154714071))).map Grid.toRows)
private def box27658_7_gram32_run0 : Option (Grid 12) := box27658_7_gram32_run0Rows.map Grid.ofRows
private theorem box27658_7_gram32_run0_eq : (box27658_7_gram28_right.bind (run row27658Orientation.signs 3 0x504154714071)) = box27658_7_gram32_run0 := by decide +kernel

private theorem box27658_7_gram32_run : box27658_7_gram28_right.bind (run row27658Orientation.signs 3 0x504154714071) = box27658_7_gram32_run0 :=
  box27658_7_gram32_run0_eq

private def box27658_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram32_run0 0 0 0 7 (73894767788959) false).map Grid.toRows)
private def box27658_7_gram32_left : Option (Grid 12) := box27658_7_gram32_leftRows.map Grid.ofRows
private theorem box27658_7_gram32_left_eq : splitChild? row27658Orientation.signs box27658_7_gram32_run0 0 0 0 7 (73894767788959) false = box27658_7_gram32_left := by decide +kernel

private def box27658_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram32_run0 0 0 0 7 (73894767788959) true).map Grid.toRows)
private def box27658_7_gram32_right : Option (Grid 12) := box27658_7_gram32_rightRows.map Grid.ofRows
private theorem box27658_7_gram32_right_eq : splitChild? row27658Orientation.signs box27658_7_gram32_run0 0 0 0 7 (73894767788959) true = box27658_7_gram32_right := by decide +kernel

private def box27658_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram32_left.bind (run row27658Orientation.signs 22 0xa2969270a950954090739740a351907340515341b29043709270a45097402130b084a0525071407132707310))).map Grid.toRows)
private def box27658_7_gram33_run0 : Option (Grid 12) := box27658_7_gram33_run0Rows.map Grid.ofRows
private theorem box27658_7_gram33_run0_eq : (box27658_7_gram32_left.bind (run row27658Orientation.signs 22 0xa2969270a950954090739740a351907340515341b29043709270a45097402130b084a0525071407132707310)) = box27658_7_gram33_run0 := by decide +kernel

private theorem box27658_7_gram33_run : box27658_7_gram32_left.bind (run row27658Orientation.signs 22 0xa2969270a950954090739740a351907340515341b29043709270a45097402130b084a0525071407132707310) = box27658_7_gram33_run0 :=
  box27658_7_gram33_run0_eq

private def box27658_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram33_run0 0 0 1 7 (-117765555153930) false).map Grid.toRows)
private def box27658_7_gram33_left : Option (Grid 12) := box27658_7_gram33_leftRows.map Grid.ofRows
private theorem box27658_7_gram33_left_eq : splitChild? row27658Orientation.signs box27658_7_gram33_run0 0 0 1 7 (-117765555153930) false = box27658_7_gram33_left := by decide +kernel

private def box27658_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram33_run0 0 0 1 7 (-117765555153930) true).map Grid.toRows)
private def box27658_7_gram33_right : Option (Grid 12) := box27658_7_gram33_rightRows.map Grid.ofRows
private theorem box27658_7_gram33_right_eq : splitChild? row27658Orientation.signs box27658_7_gram33_run0 0 0 1 7 (-117765555153930) true = box27658_7_gram33_right := by decide +kernel

private def box27658_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram33_left.bind (run row27658Orientation.signs 32 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173a763a263a753a952a3527632a321b74097409540a3b96397a296405153419270a9509540b384b08490738073a152763254714371827152715071327021707310))).map Grid.toRows)
private def box27658_7_gram34_run0 : Option (Grid 12) := box27658_7_gram34_run0Rows.map Grid.ofRows
private theorem box27658_7_gram34_run0_eq : (box27658_7_gram33_left.bind (run row27658Orientation.signs 32 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173a763a263a753a952a3527632a321b74097409540a3b96397a296405153419270a9509540b384b08490738073a152763254714371827152715071327021707310)) = box27658_7_gram34_run0 := by decide +kernel

private def box27658_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram34_run0.bind (run row27658Orientation.signs 14 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173))).map Grid.toRows)
private def box27658_7_gram34_run32 : Option (Grid 12) := box27658_7_gram34_run32Rows.map Grid.ofRows
private theorem box27658_7_gram34_run32_eq : (box27658_7_gram34_run0.bind (run row27658Orientation.signs 14 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173)) = box27658_7_gram34_run32 := by decide +kernel

private theorem box27658_7_gram34_run : box27658_7_gram33_left.bind (run row27658Orientation.signs 46 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173a763a263a753a952a3527632a321b74097409540a3b96397a296405153419270a9509540b384b08490738073a152763254714371827152715071327021707310) = box27658_7_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173a763a263a753a952a3527632a321b74097409540a3b96397a296405153419270a9509540b384b08490738073a152763254714371827152715071327021707310 box27658_7_gram34_run0_eq (box27658_7_gram34_run32_eq)

def box27658_7_gram34 : Tree 12 := .close 46 0xb1a2a152b132b281b1a7a796a296b7a5b3a5b2a5a175b593b1939173a763a263a753a952a3527632a321b74097409540a3b96397a296405153419270a9509540b384b08490738073a152763254714371827152715071327021707310
private theorem box27658_7_gram34_checked : box27658_7_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram34_run (by decide +kernel)

private def box27658_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram33_right.bind (run row27658Orientation.signs 32 0xa875a8b48573a763a453a3527632857185415341a32184704370a450a350a8b96397a296a0b4b084819340519870847092709170a950a45097409540a0b4b08490738073a152a052763254714371527150714071327021707310))).map Grid.toRows)
private def box27658_7_gram35_run0 : Option (Grid 12) := box27658_7_gram35_run0Rows.map Grid.ofRows
private theorem box27658_7_gram35_run0_eq : (box27658_7_gram33_right.bind (run row27658Orientation.signs 32 0xa875a8b48573a763a453a3527632857185415341a32184704370a450a350a8b96397a296a0b4b084819340519870847092709170a950a45097409540a0b4b08490738073a152a052763254714371527150714071327021707310)) = box27658_7_gram35_run0 := by decide +kernel

private def box27658_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram35_run0.bind (run row27658Orientation.signs 13 0xa875a8b48573a763a453a3527632857185415341a32184704370))).map Grid.toRows)
private def box27658_7_gram35_run32 : Option (Grid 12) := box27658_7_gram35_run32Rows.map Grid.ofRows
private theorem box27658_7_gram35_run32_eq : (box27658_7_gram35_run0.bind (run row27658Orientation.signs 13 0xa875a8b48573a763a453a3527632857185415341a32184704370)) = box27658_7_gram35_run32 := by decide +kernel

private theorem box27658_7_gram35_run : box27658_7_gram33_right.bind (run row27658Orientation.signs 45 0xa875a8b48573a763a453a3527632857185415341a32184704370a450a350a8b96397a296a0b4b084819340519870847092709170a950a45097409540a0b4b08490738073a152a052763254714371527150714071327021707310) = box27658_7_gram35_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xa875a8b48573a763a453a3527632857185415341a32184704370a450a350a8b96397a296a0b4b084819340519870847092709170a950a45097409540a0b4b08490738073a152a052763254714371527150714071327021707310 box27658_7_gram35_run0_eq (box27658_7_gram35_run32_eq)

def box27658_7_gram35 : Tree 12 := .close 45 0xa875a8b48573a763a453a3527632857185415341a32184704370a450a350a8b96397a296a0b4b084819340519870847092709170a950a45097409540a0b4b08490738073a152a052763254714371527150714071327021707310
private theorem box27658_7_gram35_checked : box27658_7_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram35_run (by decide +kernel)

def box27658_7_gram33 : Tree 12 := .split 22 0xa2969270a950954090739740a351907340515341b29043709270a45097402130b084a0525071407132707310 1 7 (-117765555153930) box27658_7_gram34 box27658_7_gram35
private theorem box27658_7_gram33_checked : box27658_7_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram33_run box27658_7_gram33_left_eq box27658_7_gram33_right_eq box27658_7_gram34_checked box27658_7_gram35_checked

private def box27658_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram32_right.bind (run row27658Orientation.signs 17 0x9073b290927097409540b084405140312130b3849073807343715071327097407310))).map Grid.toRows)
private def box27658_7_gram36_run0 : Option (Grid 12) := box27658_7_gram36_run0Rows.map Grid.ofRows
private theorem box27658_7_gram36_run0_eq : (box27658_7_gram32_right.bind (run row27658Orientation.signs 17 0x9073b290927097409540b084405140312130b3849073807343715071327097407310)) = box27658_7_gram36_run0 := by decide +kernel

private theorem box27658_7_gram36_run : box27658_7_gram32_right.bind (run row27658Orientation.signs 17 0x9073b290927097409540b084405140312130b3849073807343715071327097407310) = box27658_7_gram36_run0 :=
  box27658_7_gram36_run0_eq

private def box27658_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram36_run0 0 0 1 7 (-117765555153930) false).map Grid.toRows)
private def box27658_7_gram36_left : Option (Grid 12) := box27658_7_gram36_leftRows.map Grid.ofRows
private theorem box27658_7_gram36_left_eq : splitChild? row27658Orientation.signs box27658_7_gram36_run0 0 0 1 7 (-117765555153930) false = box27658_7_gram36_left := by decide +kernel

private def box27658_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram36_run0 0 0 1 7 (-117765555153930) true).map Grid.toRows)
private def box27658_7_gram36_right : Option (Grid 12) := box27658_7_gram36_rightRows.map Grid.ofRows
private theorem box27658_7_gram36_right_eq : splitChild? row27658Orientation.signs box27658_7_gram36_run0 0 0 1 7 (-117765555153930) true = box27658_7_gram36_right := by decide +kernel

private def box27658_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram36_left.bind (run row27658Orientation.signs 32 0x65a36573a352a321a3b96397a9b6a296b6a5a165b59365735273763253419270a950954065ba6397b384b593617390735073a0527632547143715071534132707310))).map Grid.toRows)
private def box27658_7_gram37_run0 : Option (Grid 12) := box27658_7_gram37_run0Rows.map Grid.ofRows
private theorem box27658_7_gram37_run0_eq : (box27658_7_gram36_left.bind (run row27658Orientation.signs 32 0x65a36573a352a321a3b96397a9b6a296b6a5a165b59365735273763253419270a950954065ba6397b384b593617390735073a0527632547143715071534132707310)) = box27658_7_gram37_run0 := by decide +kernel

private def box27658_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram37_run0.bind (run row27658Orientation.signs 1 0x65a3))).map Grid.toRows)
private def box27658_7_gram37_run32 : Option (Grid 12) := box27658_7_gram37_run32Rows.map Grid.ofRows
private theorem box27658_7_gram37_run32_eq : (box27658_7_gram37_run0.bind (run row27658Orientation.signs 1 0x65a3)) = box27658_7_gram37_run32 := by decide +kernel

private theorem box27658_7_gram37_run : box27658_7_gram36_left.bind (run row27658Orientation.signs 33 0x65a36573a352a321a3b96397a9b6a296b6a5a165b59365735273763253419270a950954065ba6397b384b593617390735073a0527632547143715071534132707310) = box27658_7_gram37_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x65a36573a352a321a3b96397a9b6a296b6a5a165b59365735273763253419270a950954065ba6397b384b593617390735073a0527632547143715071534132707310 box27658_7_gram37_run0_eq (box27658_7_gram37_run32_eq)

def box27658_7_gram37 : Tree 12 := .close 33 0x65a36573a352a321a3b96397a9b6a296b6a5a165b59365735273763253419270a950954065ba6397b384b593617390735073a0527632547143715071534132707310
private theorem box27658_7_gram37_checked : box27658_7_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram37_run (by decide +kernel)

private def box27658_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram36_right.bind (run row27658Orientation.signs 32 0xb253b5a2b281a296b2a5b593b1939173a2639253a952a352927097409540a3b9a29692539053a35140515341a9509540b384b184a05284715471437182715271507140712170))).map Grid.toRows)
private def box27658_7_gram38_run0 : Option (Grid 12) := box27658_7_gram38_run0Rows.map Grid.ofRows
private theorem box27658_7_gram38_run0_eq : (box27658_7_gram36_right.bind (run row27658Orientation.signs 32 0xb253b5a2b281a296b2a5b593b1939173a2639253a952a352927097409540a3b9a29692539053a35140515341a9509540b384b184a05284715471437182715271507140712170)) = box27658_7_gram38_run0 := by decide +kernel

private def box27658_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram38_run0.bind (run row27658Orientation.signs 3 0xb253b5a2b281))).map Grid.toRows)
private def box27658_7_gram38_run32 : Option (Grid 12) := box27658_7_gram38_run32Rows.map Grid.ofRows
private theorem box27658_7_gram38_run32_eq : (box27658_7_gram38_run0.bind (run row27658Orientation.signs 3 0xb253b5a2b281)) = box27658_7_gram38_run32 := by decide +kernel

private theorem box27658_7_gram38_run : box27658_7_gram36_right.bind (run row27658Orientation.signs 35 0xb253b5a2b281a296b2a5b593b1939173a2639253a952a352927097409540a3b9a29692539053a35140515341a9509540b384b184a05284715471437182715271507140712170) = box27658_7_gram38_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb253b5a2b281a296b2a5b593b1939173a2639253a952a352927097409540a3b9a29692539053a35140515341a9509540b384b184a05284715471437182715271507140712170 box27658_7_gram38_run0_eq (box27658_7_gram38_run32_eq)

def box27658_7_gram38 : Tree 12 := .close 35 0xb253b5a2b281a296b2a5b593b1939173a2639253a952a352927097409540a3b9a29692539053a35140515341a9509540b384b184a05284715471437182715271507140712170
private theorem box27658_7_gram38_checked : box27658_7_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram38_run (by decide +kernel)

def box27658_7_gram36 : Tree 12 := .split 17 0x9073b290927097409540b084405140312130b3849073807343715071327097407310 1 7 (-117765555153930) box27658_7_gram37 box27658_7_gram38
private theorem box27658_7_gram36_checked : box27658_7_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram36_run box27658_7_gram36_left_eq box27658_7_gram36_right_eq box27658_7_gram37_checked box27658_7_gram38_checked

def box27658_7_gram32 : Tree 12 := .split 3 0x504154714071 0 7 (73894767788959) box27658_7_gram33 box27658_7_gram36
private theorem box27658_7_gram32_checked : box27658_7_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram32_run box27658_7_gram32_left_eq box27658_7_gram32_right_eq box27658_7_gram33_checked box27658_7_gram36_checked

def box27658_7_gram28 : Tree 12 := .split 2 0xb0838071 1 7 (-121586124374482) box27658_7_gram29 box27658_7_gram32
private theorem box27658_7_gram28_checked : box27658_7_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram28_run box27658_7_gram28_left_eq box27658_7_gram28_right_eq box27658_7_gram29_checked box27658_7_gram32_checked

def box27658_7_gram18 : Tree 12 := .split 4 0xb384a45143505471 0 7 (66359315458076) box27658_7_gram19 box27658_7_gram28
theorem box27658_7_gram18_checked : box27658_7_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram18_run box27658_7_gram18_left_eq box27658_7_gram18_right_eq box27658_7_gram19_checked box27658_7_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
