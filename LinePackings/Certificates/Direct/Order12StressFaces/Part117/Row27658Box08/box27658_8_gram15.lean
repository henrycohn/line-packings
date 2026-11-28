module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram14_left.bind (run row27658Orientation.signs 9 0x21303210507386722130b083807332707310))).map Grid.toRows)
private def box27658_8_gram15_run0 : Option (Grid 12) := box27658_8_gram15_run0Rows.map Grid.ofRows
private theorem box27658_8_gram15_run0_eq : (box27658_8_gram14_left.bind (run row27658Orientation.signs 9 0x21303210507386722130b083807332707310)) = box27658_8_gram15_run0 := by decide +kernel

private theorem box27658_8_gram15_run : box27658_8_gram14_left.bind (run row27658Orientation.signs 9 0x21303210507386722130b083807332707310) = box27658_8_gram15_run0 :=
  box27658_8_gram15_run0_eq

private def box27658_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram15_run0 0 0 1 7 (-123314242102241) false).map Grid.toRows)
private def box27658_8_gram15_left : Option (Grid 12) := box27658_8_gram15_leftRows.map Grid.ofRows
private theorem box27658_8_gram15_left_eq : splitChild? row27658Orientation.signs box27658_8_gram15_run0 0 0 1 7 (-123314242102241) false = box27658_8_gram15_left := by decide +kernel

private def box27658_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram15_run0 0 0 1 7 (-123314242102241) true).map Grid.toRows)
private def box27658_8_gram15_right : Option (Grid 12) := box27658_8_gram15_rightRows.map Grid.ofRows
private theorem box27658_8_gram15_right_eq : splitChild? row27658Orientation.signs box27658_8_gram15_run0 0 0 1 7 (-123314242102241) true = box27658_8_gram15_right := by decide +kernel

private def box27658_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram15_left.bind (run row27658Orientation.signs 8 0xb0849073974054714371807140717310))).map Grid.toRows)
private def box27658_8_gram16_run0 : Option (Grid 12) := box27658_8_gram16_run0Rows.map Grid.ofRows
private theorem box27658_8_gram16_run0_eq : (box27658_8_gram15_left.bind (run row27658Orientation.signs 8 0xb0849073974054714371807140717310)) = box27658_8_gram16_run0 := by decide +kernel

private theorem box27658_8_gram16_run : box27658_8_gram15_left.bind (run row27658Orientation.signs 8 0xb0849073974054714371807140717310) = box27658_8_gram16_run0 :=
  box27658_8_gram16_run0_eq

private def box27658_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram16_run0 0 0 0 7 (59153969951594) false).map Grid.toRows)
private def box27658_8_gram16_left : Option (Grid 12) := box27658_8_gram16_leftRows.map Grid.ofRows
private theorem box27658_8_gram16_left_eq : splitChild? row27658Orientation.signs box27658_8_gram16_run0 0 0 0 7 (59153969951594) false = box27658_8_gram16_left := by decide +kernel

private def box27658_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram16_run0 0 0 0 7 (59153969951594) true).map Grid.toRows)
private def box27658_8_gram16_right : Option (Grid 12) := box27658_8_gram16_rightRows.map Grid.ofRows
private theorem box27658_8_gram16_right_eq : splitChild? row27658Orientation.signs box27658_8_gram16_run0 0 0 0 7 (59153969951594) true = box27658_8_gram16_right := by decide +kernel

private def box27658_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram16_left.bind (run row27658Orientation.signs 22 0xa2969270a950a4509740954090739740b384907340514350974053103210a052507140714051502121707310))).map Grid.toRows)
private def box27658_8_gram17_run0 : Option (Grid 12) := box27658_8_gram17_run0Rows.map Grid.ofRows
private theorem box27658_8_gram17_run0_eq : (box27658_8_gram16_left.bind (run row27658Orientation.signs 22 0xa2969270a950a4509740954090739740b384907340514350974053103210a052507140714051502121707310)) = box27658_8_gram17_run0 := by decide +kernel

private theorem box27658_8_gram17_run : box27658_8_gram16_left.bind (run row27658Orientation.signs 22 0xa2969270a950a4509740954090739740b384907340514350974053103210a052507140714051502121707310) = box27658_8_gram17_run0 :=
  box27658_8_gram17_run0_eq

private def box27658_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram17_run0 0 0 1 7 (-127635402978611) false).map Grid.toRows)
private def box27658_8_gram17_left : Option (Grid 12) := box27658_8_gram17_leftRows.map Grid.ofRows
private theorem box27658_8_gram17_left_eq : splitChild? row27658Orientation.signs box27658_8_gram17_run0 0 0 1 7 (-127635402978611) false = box27658_8_gram17_left := by decide +kernel

private def box27658_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram17_run0 0 0 1 7 (-127635402978611) true).map Grid.toRows)
private def box27658_8_gram17_right : Option (Grid 12) := box27658_8_gram17_rightRows.map Grid.ofRows
private theorem box27658_8_gram17_right_eq : splitChild? row27658Orientation.signs box27658_8_gram17_run0 0 0 1 7 (-127635402978611) true = box27658_8_gram17_right := by decide +kernel

private def box27658_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram17_left.bind (run row27658Orientation.signs 32 0x529665a3a352653253419270974095404310a3b96397a296b3a5769565a3b5939073a952a3527632653240515341a3219270974095403210a3b96397a296b3849073a952a1527632547152715021437021707310))).map Grid.toRows)
private def box27658_8_gram18_run0 : Option (Grid 12) := box27658_8_gram18_run0Rows.map Grid.ofRows
private theorem box27658_8_gram18_run0_eq : (box27658_8_gram17_left.bind (run row27658Orientation.signs 32 0x529665a3a352653253419270974095404310a3b96397a296b3a5769565a3b5939073a952a3527632653240515341a3219270974095403210a3b96397a296b3849073a952a1527632547152715021437021707310)) = box27658_8_gram18_run0 := by decide +kernel

private def box27658_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram18_run0.bind (run row27658Orientation.signs 10 0x529665a3a352653253419270974095404310a3b9))).map Grid.toRows)
private def box27658_8_gram18_run32 : Option (Grid 12) := box27658_8_gram18_run32Rows.map Grid.ofRows
private theorem box27658_8_gram18_run32_eq : (box27658_8_gram18_run0.bind (run row27658Orientation.signs 10 0x529665a3a352653253419270974095404310a3b9)) = box27658_8_gram18_run32 := by decide +kernel

private theorem box27658_8_gram18_run : box27658_8_gram17_left.bind (run row27658Orientation.signs 42 0x529665a3a352653253419270974095404310a3b96397a296b3a5769565a3b5939073a952a3527632653240515341a3219270974095403210a3b96397a296b3849073a952a1527632547152715021437021707310) = box27658_8_gram18_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x529665a3a352653253419270974095404310a3b96397a296b3a5769565a3b5939073a952a3527632653240515341a3219270974095403210a3b96397a296b3849073a952a1527632547152715021437021707310 box27658_8_gram18_run0_eq (box27658_8_gram18_run32_eq)

def box27658_8_gram18 : Tree 12 := .close 42 0x529665a3a352653253419270974095404310a3b96397a296b3a5769565a3b5939073a952a3527632653240515341a3219270974095403210a3b96397a296b3849073a952a1527632547152715021437021707310
private theorem box27658_8_gram18_checked : box27658_8_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram18_run (by decide +kernel)

private def box27658_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram17_right.bind (run row27658Orientation.signs 32 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a45043509740b54095403210a3b96397a296b2a5b0a5a0b4b084b593b193957390738073a952a1529152a05276326132547152715071407150213270917021707310))).map Grid.toRows)
private def box27658_8_gram19_run0 : Option (Grid 12) := box27658_8_gram19_run0Rows.map Grid.ofRows
private theorem box27658_8_gram19_run0_eq : (box27658_8_gram17_right.bind (run row27658Orientation.signs 32 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a45043509740b54095403210a3b96397a296b2a5b0a5a0b4b084b593b193957390738073a952a1529152a05276326132547152715071407150213270917021707310)) = box27658_8_gram19_run0 := by decide +kernel

private def box27658_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram19_run0.bind (run row27658Orientation.signs 32 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a450))).map Grid.toRows)
private def box27658_8_gram19_run32 : Option (Grid 12) := box27658_8_gram19_run32Rows.map Grid.ofRows
private theorem box27658_8_gram19_run32_eq : (box27658_8_gram19_run0.bind (run row27658Orientation.signs 32 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a450)) = box27658_8_gram19_run32 := by decide +kernel

private def box27658_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram19_run32.bind (run row27658Orientation.signs 1 0xa062))).map Grid.toRows)
private def box27658_8_gram19_run64 : Option (Grid 12) := box27658_8_gram19_run64Rows.map Grid.ofRows
private theorem box27658_8_gram19_run64_eq : (box27658_8_gram19_run32.bind (run row27658Orientation.signs 1 0xa062)) = box27658_8_gram19_run64 := by decide +kernel

private theorem box27658_8_gram19_run : box27658_8_gram17_right.bind (run row27658Orientation.signs 65 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a45043509740b54095403210a3b96397a296b2a5b0a5a0b4b084b593b193957390738073a952a1529152a05276326132547152715071407150213270917021707310) = box27658_8_gram19_run64 :=
  run_from_eq row27658Orientation.signs 32 33 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a45043509740b54095403210a3b96397a296b2a5b0a5a0b4b084b593b193957390738073a952a1529152a05276326132547152715071407150213270917021707310 box27658_8_gram19_run0_eq (run_from_eq row27658Orientation.signs 32 1 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a450 box27658_8_gram19_run32_eq (box27658_8_gram19_run64_eq))

def box27658_8_gram19 : Tree 12 := .close 65 0xa062a0526052a261a2516150a120612065ba60b9a296b6a5b0a560a5a175a0b4b0a4b08465a3a763a952a352a0527632653240515341b621a321b29084709270a45043509740b54095403210a3b96397a296b2a5b0a5a0b4b084b593b193957390738073a952a1529152a05276326132547152715071407150213270917021707310
private theorem box27658_8_gram19_checked : box27658_8_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram19_run (by decide +kernel)

def box27658_8_gram17 : Tree 12 := .split 22 0xa2969270a950a4509740954090739740b384907340514350974053103210a052507140714051502121707310 1 7 (-127635402978611) box27658_8_gram18 box27658_8_gram19
private theorem box27658_8_gram17_checked : box27658_8_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram17_run box27658_8_gram17_left_eq box27658_8_gram17_right_eq box27658_8_gram18_checked box27658_8_gram19_checked

private def box27658_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram16_right.bind (run row27658Orientation.signs 18 0xb193907391709740b3849173907380738071405140315021b29043709270217097407310))).map Grid.toRows)
private def box27658_8_gram20_run0 : Option (Grid 12) := box27658_8_gram20_run0Rows.map Grid.ofRows
private theorem box27658_8_gram20_run0_eq : (box27658_8_gram16_right.bind (run row27658Orientation.signs 18 0xb193907391709740b3849173907380738071405140315021b29043709270217097407310)) = box27658_8_gram20_run0 := by decide +kernel

private theorem box27658_8_gram20_run : box27658_8_gram16_right.bind (run row27658Orientation.signs 18 0xb193907391709740b3849173907380738071405140315021b29043709270217097407310) = box27658_8_gram20_run0 :=
  box27658_8_gram20_run0_eq

private def box27658_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram20_run0 0 0 1 7 (-127635402978611) false).map Grid.toRows)
private def box27658_8_gram20_left : Option (Grid 12) := box27658_8_gram20_leftRows.map Grid.ofRows
private theorem box27658_8_gram20_left_eq : splitChild? row27658Orientation.signs box27658_8_gram20_run0 0 0 1 7 (-127635402978611) false = box27658_8_gram20_left := by decide +kernel

private def box27658_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram20_run0 0 0 1 7 (-127635402978611) true).map Grid.toRows)
private def box27658_8_gram20_right : Option (Grid 12) := box27658_8_gram20_rightRows.map Grid.ofRows
private theorem box27658_8_gram20_right_eq : splitChild? row27658Orientation.signs box27658_8_gram20_run0 0 0 1 7 (-127635402978611) true = box27658_8_gram20_right := by decide +kernel

private def box27658_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram20_left.bind (run row27658Orientation.signs 32 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621b7909270a950974095406397b384b084b19391736173907380735073a05276326132b28154714371827152718071507140515341403150214370327021707310))).map Grid.toRows)
private def box27658_8_gram21_run0 : Option (Grid 12) := box27658_8_gram21_run0Rows.map Grid.ofRows
private theorem box27658_8_gram21_run0_eq : (box27658_8_gram20_left.bind (run row27658Orientation.signs 32 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621b7909270a950974095406397b384b084b19391736173907380735073a05276326132b28154714371827152718071507140515341403150214370327021707310)) = box27658_8_gram21_run0 := by decide +kernel

private def box27658_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram21_run0.bind (run row27658Orientation.signs 32 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621))).map Grid.toRows)
private def box27658_8_gram21_run32 : Option (Grid 12) := box27658_8_gram21_run32Rows.map Grid.ofRows
private theorem box27658_8_gram21_run32_eq : (box27658_8_gram21_run0.bind (run row27658Orientation.signs 32 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621)) = box27658_8_gram21_run32 := by decide +kernel

private def box27658_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram21_run32.bind (run row27658Orientation.signs 12 0xb1a6b18686b5b6a5a175b5936573a7639562b352a3526152))).map Grid.toRows)
private def box27658_8_gram21_run64 : Option (Grid 12) := box27658_8_gram21_run64Rows.map Grid.ofRows
private theorem box27658_8_gram21_run64_eq : (box27658_8_gram21_run32.bind (run row27658Orientation.signs 12 0xb1a6b18686b5b6a5a175b5936573a7639562b352a3526152)) = box27658_8_gram21_run64 := by decide +kernel

private theorem box27658_8_gram21_run : box27658_8_gram20_left.bind (run row27658Orientation.signs 76 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621b7909270a950974095406397b384b084b19391736173907380735073a05276326132b28154714371827152718071507140515341403150214370327021707310) = box27658_8_gram21_run64 :=
  run_from_eq row27658Orientation.signs 32 44 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621b7909270a950974095406397b384b084b19391736173907380735073a05276326132b28154714371827152718071507140515341403150214370327021707310 box27658_8_gram21_run0_eq (run_from_eq row27658Orientation.signs 32 12 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621 box27658_8_gram21_run32_eq (box27658_8_gram21_run64_eq))

def box27658_8_gram21 : Tree 12 := .close 76 0xb1a6b18686b5b6a5a175b5936573a7639562b352a352615276326132b6218621927097409540853065baa3b96397b296a296b6a5b175b593b19395736573527391739073507376326132b281a3514051854153414031b621b7909270a950974095406397b384b084b19391736173907380735073a05276326132b28154714371827152718071507140515341403150214370327021707310
private theorem box27658_8_gram21_checked : box27658_8_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram21_run (by decide +kernel)

private def box27658_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram20_right.bind (run row27658Orientation.signs 32 0x21a8a296a8b4a952a452a152a450a8b9a296a0b4a952a452a05298709270a450984097409540a296a0b4b0849073425140519270a950a45097409540a0525471527150714071405150212170))).map Grid.toRows)
private def box27658_8_gram22_run0 : Option (Grid 12) := box27658_8_gram22_run0Rows.map Grid.ofRows
private theorem box27658_8_gram22_run0_eq : (box27658_8_gram20_right.bind (run row27658Orientation.signs 32 0x21a8a296a8b4a952a452a152a450a8b9a296a0b4a952a452a05298709270a450984097409540a296a0b4b0849073425140519270a950a45097409540a0525471527150714071405150212170)) = box27658_8_gram22_run0 := by decide +kernel

private def box27658_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram22_run0.bind (run row27658Orientation.signs 6 0x21a8a296a8b4a952a452a152))).map Grid.toRows)
private def box27658_8_gram22_run32 : Option (Grid 12) := box27658_8_gram22_run32Rows.map Grid.ofRows
private theorem box27658_8_gram22_run32_eq : (box27658_8_gram22_run0.bind (run row27658Orientation.signs 6 0x21a8a296a8b4a952a452a152)) = box27658_8_gram22_run32 := by decide +kernel

private theorem box27658_8_gram22_run : box27658_8_gram20_right.bind (run row27658Orientation.signs 38 0x21a8a296a8b4a952a452a152a450a8b9a296a0b4a952a452a05298709270a450984097409540a296a0b4b0849073425140519270a950a45097409540a0525471527150714071405150212170) = box27658_8_gram22_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x21a8a296a8b4a952a452a152a450a8b9a296a0b4a952a452a05298709270a450984097409540a296a0b4b0849073425140519270a950a45097409540a0525471527150714071405150212170 box27658_8_gram22_run0_eq (box27658_8_gram22_run32_eq)

def box27658_8_gram22 : Tree 12 := .close 38 0x21a8a296a8b4a952a452a152a450a8b9a296a0b4a952a452a05298709270a450984097409540a296a0b4b0849073425140519270a950a45097409540a0525471527150714071405150212170
private theorem box27658_8_gram22_checked : box27658_8_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram22_run (by decide +kernel)

def box27658_8_gram20 : Tree 12 := .split 18 0xb193907391709740b3849173907380738071405140315021b29043709270217097407310 1 7 (-127635402978611) box27658_8_gram21 box27658_8_gram22
private theorem box27658_8_gram20_checked : box27658_8_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram20_run box27658_8_gram20_left_eq box27658_8_gram20_right_eq box27658_8_gram21_checked box27658_8_gram22_checked

def box27658_8_gram16 : Tree 12 := .split 8 0xb0849073974054714371807140717310 0 7 (59153969951594) box27658_8_gram17 box27658_8_gram20
private theorem box27658_8_gram16_checked : box27658_8_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram16_run box27658_8_gram16_left_eq box27658_8_gram16_right_eq box27658_8_gram17_checked box27658_8_gram20_checked

private def box27658_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram15_right.bind (run row27658Orientation.signs 28 0xa450a0b49053a4509540a0b4b184b19390539170a45097409540b384b084405153414350531032108073a052547150714071502121707310))).map Grid.toRows)
private def box27658_8_gram23_run0 : Option (Grid 12) := box27658_8_gram23_run0Rows.map Grid.ofRows
private theorem box27658_8_gram23_run0_eq : (box27658_8_gram15_right.bind (run row27658Orientation.signs 28 0xa450a0b49053a4509540a0b4b184b19390539170a45097409540b384b084405153414350531032108073a052547150714071502121707310)) = box27658_8_gram23_run0 := by decide +kernel

private theorem box27658_8_gram23_run : box27658_8_gram15_right.bind (run row27658Orientation.signs 28 0xa450a0b49053a4509540a0b4b184b19390539170a45097409540b384b084405153414350531032108073a052547150714071502121707310) = box27658_8_gram23_run0 :=
  box27658_8_gram23_run0_eq

private def box27658_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram23_run0 0 0 0 7 (59153969951594) false).map Grid.toRows)
private def box27658_8_gram23_left : Option (Grid 12) := box27658_8_gram23_leftRows.map Grid.ofRows
private theorem box27658_8_gram23_left_eq : splitChild? row27658Orientation.signs box27658_8_gram23_run0 0 0 0 7 (59153969951594) false = box27658_8_gram23_left := by decide +kernel

private def box27658_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram23_run0 0 0 0 7 (59153969951594) true).map Grid.toRows)
private def box27658_8_gram23_right : Option (Grid 12) := box27658_8_gram23_rightRows.map Grid.ofRows
private theorem box27658_8_gram23_right_eq : splitChild? row27658Orientation.signs box27658_8_gram23_run0 0 0 0 7 (59153969951594) true = box27658_8_gram23_right := by decide +kernel

private def box27658_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram23_left.bind (run row27658Orientation.signs 32 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a45073509740954085402130612053105210321063976097b0a5a0b4b084b5939073807376326132b281507140519541534150214370327091702170735097407310))).map Grid.toRows)
private def box27658_8_gram24_run0 : Option (Grid 12) := box27658_8_gram24_run0Rows.map Grid.ofRows
private theorem box27658_8_gram24_run0_eq : (box27658_8_gram23_left.bind (run row27658Orientation.signs 32 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a45073509740954085402130612053105210321063976097b0a5a0b4b084b5939073807376326132b281507140519541534150214370327091702170735097407310)) = box27658_8_gram24_run0 := by decide +kernel

private def box27658_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram24_run0.bind (run row27658Orientation.signs 32 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a450))).map Grid.toRows)
private def box27658_8_gram24_run32 : Option (Grid 12) := box27658_8_gram24_run32Rows.map Grid.ofRows
private theorem box27658_8_gram24_run32_eq : (box27658_8_gram24_run0.bind (run row27658Orientation.signs 32 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a450)) = box27658_8_gram24_run32 := by decide +kernel

private def box27658_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram24_run32.bind (run row27658Orientation.signs 3 0xa653a362a352))).map Grid.toRows)
private def box27658_8_gram24_run64 : Option (Grid 12) := box27658_8_gram24_run64Rows.map Grid.ofRows
private theorem box27658_8_gram24_run64_eq : (box27658_8_gram24_run32.bind (run row27658Orientation.signs 3 0xa653a362a352)) = box27658_8_gram24_run64 := by decide +kernel

private theorem box27658_8_gram24_run : box27658_8_gram23_left.bind (run row27658Orientation.signs 67 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a45073509740954085402130612053105210321063976097b0a5a0b4b084b5939073807376326132b281507140519541534150214370327091702170735097407310) = box27658_8_gram24_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a45073509740954085402130612053105210321063976097b0a5a0b4b084b5939073807376326132b281507140519541534150214370327091702170735097407310 box27658_8_gram24_run0_eq (run_from_eq row27658Orientation.signs 32 3 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a450 box27658_8_gram24_run32_eq (box27658_8_gram24_run64_eq))

def box27658_8_gram24 : Tree 12 := .close 67 0xa653a362a35263526532a2512130a1205310321065baa39763975287a296b6a5a0b4b0a4b584b084807392537632653240518541b6215021b2908570847092708270a950a45073509740954085402130612053105210321063976097b0a5a0b4b084b5939073807376326132b281507140519541534150214370327091702170735097407310
private theorem box27658_8_gram24_checked : box27658_8_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram24_run (by decide +kernel)

private def box27658_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram23_right.bind (run row27658Orientation.signs 29 0xa296a3219270a950a450a35197409540a152a296a0b4907376329270a950a450974095403210b084907380735271807150213270217097407310))).map Grid.toRows)
private def box27658_8_gram25_run0 : Option (Grid 12) := box27658_8_gram25_run0Rows.map Grid.ofRows
private theorem box27658_8_gram25_run0_eq : (box27658_8_gram23_right.bind (run row27658Orientation.signs 29 0xa296a3219270a950a450a35197409540a152a296a0b4907376329270a950a450974095403210b084907380735271807150213270217097407310)) = box27658_8_gram25_run0 := by decide +kernel

private theorem box27658_8_gram25_run : box27658_8_gram23_right.bind (run row27658Orientation.signs 29 0xa296a3219270a950a450a35197409540a152a296a0b4907376329270a950a450974095403210b084907380735271807150213270217097407310) = box27658_8_gram25_run0 :=
  box27658_8_gram25_run0_eq

private def box27658_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram25_run0 0 0 1 7 (-118993081225871) false).map Grid.toRows)
private def box27658_8_gram25_left : Option (Grid 12) := box27658_8_gram25_leftRows.map Grid.ofRows
private theorem box27658_8_gram25_left_eq : splitChild? row27658Orientation.signs box27658_8_gram25_run0 0 0 1 7 (-118993081225871) false = box27658_8_gram25_left := by decide +kernel

private def box27658_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram25_run0 0 0 1 7 (-118993081225871) true).map Grid.toRows)
private def box27658_8_gram25_right : Option (Grid 12) := box27658_8_gram25_rightRows.map Grid.ofRows
private theorem box27658_8_gram25_right_eq : splitChild? row27658Orientation.signs box27658_8_gram25_run0 0 0 1 7 (-118993081225871) true = box27658_8_gram25_right := by decide +kernel

private def box27658_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram25_left.bind (run row27658Orientation.signs 32 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193907376326132425140515341987084704370927082709170a950a45098409740954032106397a0b4b08490738073a15254715271807150714051502121707310))).map Grid.toRows)
private def box27658_8_gram26_run0 : Option (Grid 12) := box27658_8_gram26_run0Rows.map Grid.ofRows
private theorem box27658_8_gram26_run0_eq : (box27658_8_gram25_left.bind (run row27658Orientation.signs 32 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193907376326132425140515341987084704370927082709170a950a45098409740954032106397a0b4b08490738073a15254715271807150714051502121707310)) = box27658_8_gram26_run0 := by decide +kernel

private def box27658_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram26_run0.bind (run row27658Orientation.signs 32 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193))).map Grid.toRows)
private def box27658_8_gram26_run32 : Option (Grid 12) := box27658_8_gram26_run32Rows.map Grid.ofRows
private theorem box27658_8_gram26_run32_eq : (box27658_8_gram26_run0.bind (run row27658Orientation.signs 32 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193)) = box27658_8_gram26_run32 := by decide +kernel

private def box27658_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram26_run32.bind (run row27658Orientation.signs 7 0xa5325271a261326132a861a821a8))).map Grid.toRows)
private def box27658_8_gram26_run64 : Option (Grid 12) := box27658_8_gram26_run64Rows.map Grid.ofRows
private theorem box27658_8_gram26_run64_eq : (box27658_8_gram26_run32.bind (run row27658Orientation.signs 7 0xa5325271a261326132a861a821a8)) = box27658_8_gram26_run64 := by decide +kernel

private theorem box27658_8_gram26_run : box27658_8_gram25_left.bind (run row27658Orientation.signs 71 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193907376326132425140515341987084704370927082709170a950a45098409740954032106397a0b4b08490738073a15254715271807150714051502121707310) = box27658_8_gram26_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193907376326132425140515341987084704370927082709170a950a45098409740954032106397a0b4b08490738073a15254715271807150714051502121707310 box27658_8_gram26_run0_eq (run_from_eq row27658Orientation.signs 32 7 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193 box27658_8_gram26_run32_eq (box27658_8_gram26_run64_eq))

def box27658_8_gram26 : Tree 12 := .close 71 0xa5325271a261326132a861a821a86397a387a796a296a8b48193a753a952a452a352a152763261325341a821862198708470437092704270a450a35097409540a8b96397a296a0b4b08491748193907376326132425140515341987084704370927082709170a950a45098409740954032106397a0b4b08490738073a15254715271807150714051502121707310
private theorem box27658_8_gram26_checked : box27658_8_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram26_run (by decide +kernel)

private def box27658_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram25_right.bind (run row27658Orientation.signs 32 0x218686a5a8b465a381938573a3526532613285415341a82186219870847082709170a450a3504350984097408130531032106397a0b4b08490738073a152a05276326132547152715071407140515021327021707310))).map Grid.toRows)
private def box27658_8_gram27_run0 : Option (Grid 12) := box27658_8_gram27_run0Rows.map Grid.ofRows
private theorem box27658_8_gram27_run0_eq : (box27658_8_gram25_right.bind (run row27658Orientation.signs 32 0x218686a5a8b465a381938573a3526532613285415341a82186219870847082709170a450a3504350984097408130531032106397a0b4b08490738073a152a05276326132547152715071407140515021327021707310)) = box27658_8_gram27_run0 := by decide +kernel

private def box27658_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram27_run0.bind (run row27658Orientation.signs 11 0x218686a5a8b465a381938573a3526532613285415341))).map Grid.toRows)
private def box27658_8_gram27_run32 : Option (Grid 12) := box27658_8_gram27_run32Rows.map Grid.ofRows
private theorem box27658_8_gram27_run32_eq : (box27658_8_gram27_run0.bind (run row27658Orientation.signs 11 0x218686a5a8b465a381938573a3526532613285415341)) = box27658_8_gram27_run32 := by decide +kernel

private theorem box27658_8_gram27_run : box27658_8_gram25_right.bind (run row27658Orientation.signs 43 0x218686a5a8b465a381938573a3526532613285415341a82186219870847082709170a450a3504350984097408130531032106397a0b4b08490738073a152a05276326132547152715071407140515021327021707310) = box27658_8_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x218686a5a8b465a381938573a3526532613285415341a82186219870847082709170a450a3504350984097408130531032106397a0b4b08490738073a152a05276326132547152715071407140515021327021707310 box27658_8_gram27_run0_eq (box27658_8_gram27_run32_eq)

def box27658_8_gram27 : Tree 12 := .close 43 0x218686a5a8b465a381938573a3526532613285415341a82186219870847082709170a450a3504350984097408130531032106397a0b4b08490738073a152a05276326132547152715071407140515021327021707310
private theorem box27658_8_gram27_checked : box27658_8_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram27_run (by decide +kernel)

def box27658_8_gram25 : Tree 12 := .split 29 0xa296a3219270a950a450a35197409540a152a296a0b4907376329270a950a450974095403210b084907380735271807150213270217097407310 1 7 (-118993081225871) box27658_8_gram26 box27658_8_gram27
private theorem box27658_8_gram25_checked : box27658_8_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram25_run box27658_8_gram25_left_eq box27658_8_gram25_right_eq box27658_8_gram26_checked box27658_8_gram27_checked

def box27658_8_gram23 : Tree 12 := .split 28 0xa450a0b49053a4509540a0b4b184b19390539170a45097409540b384b084405153414350531032108073a052547150714071502121707310 0 7 (59153969951594) box27658_8_gram24 box27658_8_gram25
private theorem box27658_8_gram23_checked : box27658_8_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram23_run box27658_8_gram23_left_eq box27658_8_gram23_right_eq box27658_8_gram24_checked box27658_8_gram25_checked

def box27658_8_gram15 : Tree 12 := .split 9 0x21303210507386722130b083807332707310 1 7 (-123314242102241) box27658_8_gram16 box27658_8_gram23
theorem box27658_8_gram15_checked : box27658_8_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram15_run box27658_8_gram15_left_eq box27658_8_gram15_right_eq box27658_8_gram16_checked box27658_8_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
