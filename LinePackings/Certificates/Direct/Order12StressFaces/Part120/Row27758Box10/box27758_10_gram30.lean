module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

/-! # Gram checks for row 27758 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_10_gram30_run : box27758_10_gram29_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram29_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram29_left

private def box27758_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram29_left 0 0 1 9 (92036031765986) false).map Grid.toRows)
private def box27758_10_gram30_left : Option (Grid 12) := box27758_10_gram30_leftRows.map Grid.ofRows
private theorem box27758_10_gram30_left_eq : splitChild? row27758Orientation.signs box27758_10_gram29_left 0 0 1 9 (92036031765986) false = box27758_10_gram30_left := by decide +kernel

private def box27758_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram29_left 0 0 1 9 (92036031765986) true).map Grid.toRows)
private def box27758_10_gram30_right : Option (Grid 12) := box27758_10_gram30_rightRows.map Grid.ofRows
private theorem box27758_10_gram30_right_eq : splitChild? row27758Orientation.signs box27758_10_gram29_left 0 0 1 9 (92036031765986) true = box27758_10_gram30_right := by decide +kernel

private def box27758_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram30_left.bind (run row27758Orientation.signs 14 0x40966094905360725341403195407694705475914391509140919741))).map Grid.toRows)
private def box27758_10_gram31_run0 : Option (Grid 12) := box27758_10_gram31_run0Rows.map Grid.ofRows
private theorem box27758_10_gram31_run0_eq : (box27758_10_gram30_left.bind (run row27758Orientation.signs 14 0x40966094905360725341403195407694705475914391509140919741)) = box27758_10_gram31_run0 := by decide +kernel

private theorem box27758_10_gram31_run : box27758_10_gram30_left.bind (run row27758Orientation.signs 14 0x40966094905360725341403195407694705475914391509140919741) = box27758_10_gram31_run0 :=
  box27758_10_gram31_run0_eq

def box27758_10_gram31 : Tree 12 := .close 14 0x40966094905360725341403195407694705475914391509140919741
private theorem box27758_10_gram31_checked : box27758_10_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram31_run (by decide +kernel)

private theorem box27758_10_gram32_run : box27758_10_gram30_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram30_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram30_right

private def box27758_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram30_right 0 0 4 6 (-95818242043254) false).map Grid.toRows)
private def box27758_10_gram32_left : Option (Grid 12) := box27758_10_gram32_leftRows.map Grid.ofRows
private theorem box27758_10_gram32_left_eq : splitChild? row27758Orientation.signs box27758_10_gram30_right 0 0 4 6 (-95818242043254) false = box27758_10_gram32_left := by decide +kernel

private def box27758_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram30_right 0 0 4 6 (-95818242043254) true).map Grid.toRows)
private def box27758_10_gram32_right : Option (Grid 12) := box27758_10_gram32_rightRows.map Grid.ofRows
private theorem box27758_10_gram32_right_eq : splitChild? row27758Orientation.signs box27758_10_gram30_right 0 0 4 6 (-95818242043254) true = box27758_10_gram32_right := by decide +kernel

private def box27758_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram32_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_10_gram33_run0 : Option (Grid 12) := box27758_10_gram33_run0Rows.map Grid.ofRows
private theorem box27758_10_gram33_run0_eq : (box27758_10_gram32_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_10_gram33_run0 := by decide +kernel

private theorem box27758_10_gram33_run : box27758_10_gram32_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_10_gram33_run0 :=
  box27758_10_gram33_run0_eq

private def box27758_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram33_run0 0 0 1 9 (111338639490784) false).map Grid.toRows)
private def box27758_10_gram33_left : Option (Grid 12) := box27758_10_gram33_leftRows.map Grid.ofRows
private theorem box27758_10_gram33_left_eq : splitChild? row27758Orientation.signs box27758_10_gram33_run0 0 0 1 9 (111338639490784) false = box27758_10_gram33_left := by decide +kernel

private def box27758_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram33_run0 0 0 1 9 (111338639490784) true).map Grid.toRows)
private def box27758_10_gram33_right : Option (Grid 12) := box27758_10_gram33_rightRows.map Grid.ofRows
private theorem box27758_10_gram33_right_eq : splitChild? row27758Orientation.signs box27758_10_gram33_run0 0 0 1 9 (111338639490784) true = box27758_10_gram33_right := by decide +kernel

private def box27758_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram33_left.bind (run row27758Orientation.signs 12 0x609490536072534140317694705475914391509197419541))).map Grid.toRows)
private def box27758_10_gram34_run0 : Option (Grid 12) := box27758_10_gram34_run0Rows.map Grid.ofRows
private theorem box27758_10_gram34_run0_eq : (box27758_10_gram33_left.bind (run row27758Orientation.signs 12 0x609490536072534140317694705475914391509197419541)) = box27758_10_gram34_run0 := by decide +kernel

private theorem box27758_10_gram34_run : box27758_10_gram33_left.bind (run row27758Orientation.signs 12 0x609490536072534140317694705475914391509197419541) = box27758_10_gram34_run0 :=
  box27758_10_gram34_run0_eq

def box27758_10_gram34 : Tree 12 := .close 12 0x609490536072534140317694705475914391509197419541
private theorem box27758_10_gram34_checked : box27758_10_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram34_run (by decide +kernel)

private def box27758_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram33_right.bind (run row27758Orientation.signs 20 0x70547591976476207054859390537591978153414031709460948193439150914091974195419031))).map Grid.toRows)
private def box27758_10_gram35_run0 : Option (Grid 12) := box27758_10_gram35_run0Rows.map Grid.ofRows
private theorem box27758_10_gram35_run0_eq : (box27758_10_gram33_right.bind (run row27758Orientation.signs 20 0x70547591976476207054859390537591978153414031709460948193439150914091974195419031)) = box27758_10_gram35_run0 := by decide +kernel

private theorem box27758_10_gram35_run : box27758_10_gram33_right.bind (run row27758Orientation.signs 20 0x70547591976476207054859390537591978153414031709460948193439150914091974195419031) = box27758_10_gram35_run0 :=
  box27758_10_gram35_run0_eq

private def box27758_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram35_run0 0 0 4 6 (-107021585650406) false).map Grid.toRows)
private def box27758_10_gram35_left : Option (Grid 12) := box27758_10_gram35_leftRows.map Grid.ofRows
private theorem box27758_10_gram35_left_eq : splitChild? row27758Orientation.signs box27758_10_gram35_run0 0 0 4 6 (-107021585650406) false = box27758_10_gram35_left := by decide +kernel

private def box27758_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram35_run0 0 0 4 6 (-107021585650406) true).map Grid.toRows)
private def box27758_10_gram35_right : Option (Grid 12) := box27758_10_gram35_rightRows.map Grid.ofRows
private theorem box27758_10_gram35_right_eq : splitChild? row27758Orientation.signs box27758_10_gram35_run0 0 0 4 6 (-107021585650406) true = box27758_10_gram35_right := by decide +kernel

private def box27758_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram35_left.bind (run row27758Orientation.signs 4 0x7062764161946094))).map Grid.toRows)
private def box27758_10_gram36_run0 : Option (Grid 12) := box27758_10_gram36_run0Rows.map Grid.ofRows
private theorem box27758_10_gram36_run0_eq : (box27758_10_gram35_left.bind (run row27758Orientation.signs 4 0x7062764161946094)) = box27758_10_gram36_run0 := by decide +kernel

private theorem box27758_10_gram36_run : box27758_10_gram35_left.bind (run row27758Orientation.signs 4 0x7062764161946094) = box27758_10_gram36_run0 :=
  box27758_10_gram36_run0_eq

def box27758_10_gram36 : Tree 12 := .close 4 0x7062764161946094
private theorem box27758_10_gram36_checked : box27758_10_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram36_run (by decide +kernel)

private def box27758_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram35_right.bind (run row27758Orientation.signs 27 0x50a66072a062a28182718261a0618741764121608695a16565746174827175906540762071949764a164607270627641762061946094))).map Grid.toRows)
private def box27758_10_gram37_run0 : Option (Grid 12) := box27758_10_gram37_run0Rows.map Grid.ofRows
private theorem box27758_10_gram37_run0_eq : (box27758_10_gram35_right.bind (run row27758Orientation.signs 27 0x50a66072a062a28182718261a0618741764121608695a16565746174827175906540762071949764a164607270627641762061946094)) = box27758_10_gram37_run0 := by decide +kernel

private theorem box27758_10_gram37_run : box27758_10_gram35_right.bind (run row27758Orientation.signs 27 0x50a66072a062a28182718261a0618741764121608695a16565746174827175906540762071949764a164607270627641762061946094) = box27758_10_gram37_run0 :=
  box27758_10_gram37_run0_eq

def box27758_10_gram37 : Tree 12 := .close 27 0x50a66072a062a28182718261a0618741764121608695a16565746174827175906540762071949764a164607270627641762061946094
private theorem box27758_10_gram37_checked : box27758_10_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram37_run (by decide +kernel)

def box27758_10_gram35 : Tree 12 := .split 20 0x70547591976476207054859390537591978153414031709460948193439150914091974195419031 4 6 (-107021585650406) box27758_10_gram36 box27758_10_gram37
private theorem box27758_10_gram35_checked : box27758_10_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram35_run box27758_10_gram35_left_eq box27758_10_gram35_right_eq box27758_10_gram36_checked box27758_10_gram37_checked

def box27758_10_gram33 : Tree 12 := .split 1 0x9764 1 9 (111338639490784) box27758_10_gram34 box27758_10_gram35
private theorem box27758_10_gram33_checked : box27758_10_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram33_run box27758_10_gram33_left_eq box27758_10_gram33_right_eq box27758_10_gram34_checked box27758_10_gram35_checked

private theorem box27758_10_gram38_run : box27758_10_gram32_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram32_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram32_right

private def box27758_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram32_right 0 0 1 9 (111338639490784) false).map Grid.toRows)
private def box27758_10_gram38_left : Option (Grid 12) := box27758_10_gram38_leftRows.map Grid.ofRows
private theorem box27758_10_gram38_left_eq : splitChild? row27758Orientation.signs box27758_10_gram32_right 0 0 1 9 (111338639490784) false = box27758_10_gram38_left := by decide +kernel

private def box27758_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram32_right 0 0 1 9 (111338639490784) true).map Grid.toRows)
private def box27758_10_gram38_right : Option (Grid 12) := box27758_10_gram38_rightRows.map Grid.ofRows
private theorem box27758_10_gram38_right_eq : splitChild? row27758Orientation.signs box27758_10_gram32_right 0 0 1 9 (111338639490784) true = box27758_10_gram38_right := by decide +kernel

private def box27758_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram38_left.bind (run row27758Orientation.signs 26 0x97417620a49571947094609470548593905375919764954076207094609470549053759197815341403181934391509197419541))).map Grid.toRows)
private def box27758_10_gram39_run0 : Option (Grid 12) := box27758_10_gram39_run0Rows.map Grid.ofRows
private theorem box27758_10_gram39_run0_eq : (box27758_10_gram38_left.bind (run row27758Orientation.signs 26 0x97417620a49571947094609470548593905375919764954076207094609470549053759197815341403181934391509197419541)) = box27758_10_gram39_run0 := by decide +kernel

private theorem box27758_10_gram39_run : box27758_10_gram38_left.bind (run row27758Orientation.signs 26 0x97417620a49571947094609470548593905375919764954076207094609470549053759197815341403181934391509197419541) = box27758_10_gram39_run0 :=
  box27758_10_gram39_run0_eq

private def box27758_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram39_run0 0 0 4 6 (-84614898436102) false).map Grid.toRows)
private def box27758_10_gram39_left : Option (Grid 12) := box27758_10_gram39_leftRows.map Grid.ofRows
private theorem box27758_10_gram39_left_eq : splitChild? row27758Orientation.signs box27758_10_gram39_run0 0 0 4 6 (-84614898436102) false = box27758_10_gram39_left := by decide +kernel

private def box27758_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram39_run0 0 0 4 6 (-84614898436102) true).map Grid.toRows)
private def box27758_10_gram39_right : Option (Grid 12) := box27758_10_gram39_rightRows.map Grid.ofRows
private theorem box27758_10_gram39_right_eq : splitChild? row27758Orientation.signs box27758_10_gram39_run0 0 0 4 6 (-84614898436102) true = box27758_10_gram39_right := by decide +kernel

private def box27758_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram39_left.bind (run row27758Orientation.signs 3 0x409660727694))).map Grid.toRows)
private def box27758_10_gram40_run0 : Option (Grid 12) := box27758_10_gram40_run0Rows.map Grid.ofRows
private theorem box27758_10_gram40_run0_eq : (box27758_10_gram39_left.bind (run row27758Orientation.signs 3 0x409660727694)) = box27758_10_gram40_run0 := by decide +kernel

private theorem box27758_10_gram40_run : box27758_10_gram39_left.bind (run row27758Orientation.signs 3 0x409660727694) = box27758_10_gram40_run0 :=
  box27758_10_gram40_run0_eq

def box27758_10_gram40 : Tree 12 := .close 3 0x409660727694
private theorem box27758_10_gram40_checked : box27758_10_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram40_run (by decide +kernel)

private def box27758_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram39_right.bind (run row27758Orientation.signs 32 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764736452737632325073645273974152603250762052977194709497647364a1649253a062759152619741927021606540762052a6719461947094609465749764))).map Grid.toRows)
private def box27758_10_gram41_run0 : Option (Grid 12) := box27758_10_gram41_run0Rows.map Grid.ofRows
private theorem box27758_10_gram41_run0_eq : (box27758_10_gram39_right.bind (run row27758Orientation.signs 32 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764736452737632325073645273974152603250762052977194709497647364a1649253a062759152619741927021606540762052a6719461947094609465749764)) = box27758_10_gram41_run0 := by decide +kernel

private def box27758_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram41_run0.bind (run row27758Orientation.signs 32 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764))).map Grid.toRows)
private def box27758_10_gram41_run32 : Option (Grid 12) := box27758_10_gram41_run32Rows.map Grid.ofRows
private theorem box27758_10_gram41_run32_eq : (box27758_10_gram41_run0.bind (run row27758Orientation.signs 32 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764)) = box27758_10_gram41_run32 := by decide +kernel

private def box27758_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram41_run32.bind (run row27758Orientation.signs 16 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450))).map Grid.toRows)
private def box27758_10_gram41_run64 : Option (Grid 12) := box27758_10_gram41_run64Rows.map Grid.ofRows
private theorem box27758_10_gram41_run64_eq : (box27758_10_gram41_run32.bind (run row27758Orientation.signs 16 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450)) = box27758_10_gram41_run64 := by decide +kernel

private theorem box27758_10_gram41_run : box27758_10_gram39_right.bind (run row27758Orientation.signs 80 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764736452737632325073645273974152603250762052977194709497647364a1649253a062759152619741927021606540762052a6719461947094609465749764) = box27758_10_gram41_run64 :=
  run_from_eq row27758Orientation.signs 32 48 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764736452737632325073645273974152603250762052977194709497647364a1649253a062759152619741927021606540762052a6719461947094609465749764 box27758_10_gram41_run0_eq (run_from_eq row27758Orientation.signs 32 16 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764 box27758_10_gram41_run32_eq (box27758_10_gram41_run64_eq))

def box27758_10_gram41 : Tree 12 := .close 80 0x65a3a3523250a398a896a296a98686a586956574527376327391a841a950a450925032506540a165719465749764736452735263607276327391a051974132506540a16576947194657497647364527360727632739197413250769471949764736452737632325073645273974152603250762052977194709497647364a1649253a062759152619741927021606540762052a6719461947094609465749764
private theorem box27758_10_gram41_checked : box27758_10_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram41_run (by decide +kernel)

def box27758_10_gram39 : Tree 12 := .split 26 0x97417620a49571947094609470548593905375919764954076207094609470549053759197815341403181934391509197419541 4 6 (-84614898436102) box27758_10_gram40 box27758_10_gram41
private theorem box27758_10_gram39_checked : box27758_10_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram39_run box27758_10_gram39_left_eq box27758_10_gram39_right_eq box27758_10_gram40_checked box27758_10_gram41_checked

private def box27758_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram38_right.bind (run row27758Orientation.signs 7 0x4031758485934391509195419031))).map Grid.toRows)
private def box27758_10_gram42_run0 : Option (Grid 12) := box27758_10_gram42_run0Rows.map Grid.ofRows
private theorem box27758_10_gram42_run0_eq : (box27758_10_gram38_right.bind (run row27758Orientation.signs 7 0x4031758485934391509195419031)) = box27758_10_gram42_run0 := by decide +kernel

private theorem box27758_10_gram42_run : box27758_10_gram38_right.bind (run row27758Orientation.signs 7 0x4031758485934391509195419031) = box27758_10_gram42_run0 :=
  box27758_10_gram42_run0_eq

private def box27758_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram42_run0 0 0 4 6 (-84614898436102) false).map Grid.toRows)
private def box27758_10_gram42_left : Option (Grid 12) := box27758_10_gram42_leftRows.map Grid.ofRows
private theorem box27758_10_gram42_left_eq : splitChild? row27758Orientation.signs box27758_10_gram42_run0 0 0 4 6 (-84614898436102) false = box27758_10_gram42_left := by decide +kernel

private def box27758_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram42_run0 0 0 4 6 (-84614898436102) true).map Grid.toRows)
private def box27758_10_gram42_right : Option (Grid 12) := box27758_10_gram42_rightRows.map Grid.ofRows
private theorem box27758_10_gram42_right_eq : splitChild? row27758Orientation.signs box27758_10_gram42_run0 0 0 4 6 (-84614898436102) true = box27758_10_gram42_right := by decide +kernel

private def box27758_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram42_left.bind (run row27758Orientation.signs 5 0x97647620709460947054))).map Grid.toRows)
private def box27758_10_gram43_run0 : Option (Grid 12) := box27758_10_gram43_run0Rows.map Grid.ofRows
private theorem box27758_10_gram43_run0_eq : (box27758_10_gram42_left.bind (run row27758Orientation.signs 5 0x97647620709460947054)) = box27758_10_gram43_run0 := by decide +kernel

private theorem box27758_10_gram43_run : box27758_10_gram42_left.bind (run row27758Orientation.signs 5 0x97647620709460947054) = box27758_10_gram43_run0 :=
  box27758_10_gram43_run0_eq

private def box27758_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram43_run0 0 0 1 9 (120989943353183) false).map Grid.toRows)
private def box27758_10_gram43_left : Option (Grid 12) := box27758_10_gram43_leftRows.map Grid.ofRows
private theorem box27758_10_gram43_left_eq : splitChild? row27758Orientation.signs box27758_10_gram43_run0 0 0 1 9 (120989943353183) false = box27758_10_gram43_left := by decide +kernel

private def box27758_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram43_run0 0 0 1 9 (120989943353183) true).map Grid.toRows)
private def box27758_10_gram43_right : Option (Grid 12) := box27758_10_gram43_rightRows.map Grid.ofRows
private theorem box27758_10_gram43_right_eq : splitChild? row27758Orientation.signs box27758_10_gram43_run0 0 0 1 9 (120989943353183) true = box27758_10_gram43_right := by decide +kernel

private def box27758_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram43_left.bind (run row27758Orientation.signs 32 0xa085a0656574a0628091a061a841654075307620a165609465747364a16485939053607270627641534140317620a49565946194609470548493819375914391509195419031))).map Grid.toRows)
private def box27758_10_gram44_run0 : Option (Grid 12) := box27758_10_gram44_run0Rows.map Grid.ofRows
private theorem box27758_10_gram44_run0_eq : (box27758_10_gram43_left.bind (run row27758Orientation.signs 32 0xa085a0656574a0628091a061a841654075307620a165609465747364a16485939053607270627641534140317620a49565946194609470548493819375914391509195419031)) = box27758_10_gram44_run0 := by decide +kernel

private def box27758_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram44_run0.bind (run row27758Orientation.signs 3 0xa085a0656574))).map Grid.toRows)
private def box27758_10_gram44_run32 : Option (Grid 12) := box27758_10_gram44_run32Rows.map Grid.ofRows
private theorem box27758_10_gram44_run32_eq : (box27758_10_gram44_run0.bind (run row27758Orientation.signs 3 0xa085a0656574)) = box27758_10_gram44_run32 := by decide +kernel

private theorem box27758_10_gram44_run : box27758_10_gram43_left.bind (run row27758Orientation.signs 35 0xa085a0656574a0628091a061a841654075307620a165609465747364a16485939053607270627641534140317620a49565946194609470548493819375914391509195419031) = box27758_10_gram44_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0xa085a0656574a0628091a061a841654075307620a165609465747364a16485939053607270627641534140317620a49565946194609470548493819375914391509195419031 box27758_10_gram44_run0_eq (box27758_10_gram44_run32_eq)

def box27758_10_gram44 : Tree 12 := .close 35 0xa085a0656574a0628091a061a841654075307620a165609465747364a16485939053607270627641534140317620a49565946194609470548493819375914391509195419031
private theorem box27758_10_gram44_checked : box27758_10_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram44_run (by decide +kernel)

private def box27758_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram43_right.bind (run row27758Orientation.signs 30 0x85baa861a821a16565748271a261826121607620a16570946094b584a164705475918271974187418541654140318694619484938193439150919031))).map Grid.toRows)
private def box27758_10_gram45_run0 : Option (Grid 12) := box27758_10_gram45_run0Rows.map Grid.ofRows
private theorem box27758_10_gram45_run0_eq : (box27758_10_gram43_right.bind (run row27758Orientation.signs 30 0x85baa861a821a16565748271a261826121607620a16570946094b584a164705475918271974187418541654140318694619484938193439150919031)) = box27758_10_gram45_run0 := by decide +kernel

private theorem box27758_10_gram45_run : box27758_10_gram43_right.bind (run row27758Orientation.signs 30 0x85baa861a821a16565748271a261826121607620a16570946094b584a164705475918271974187418541654140318694619484938193439150919031) = box27758_10_gram45_run0 :=
  box27758_10_gram45_run0_eq

def box27758_10_gram45 : Tree 12 := .close 30 0x85baa861a821a16565748271a261826121607620a16570946094b584a164705475918271974187418541654140318694619484938193439150919031
private theorem box27758_10_gram45_checked : box27758_10_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram45_run (by decide +kernel)

def box27758_10_gram43 : Tree 12 := .split 5 0x97647620709460947054 1 9 (120989943353183) box27758_10_gram44 box27758_10_gram45
private theorem box27758_10_gram43_checked : box27758_10_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram43_run box27758_10_gram43_left_eq box27758_10_gram43_right_eq box27758_10_gram44_checked box27758_10_gram45_checked

private def box27758_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram42_right.bind (run row27758Orientation.signs 5 0x97647620709460947054))).map Grid.toRows)
private def box27758_10_gram46_run0 : Option (Grid 12) := box27758_10_gram46_run0Rows.map Grid.ofRows
private theorem box27758_10_gram46_run0_eq : (box27758_10_gram42_right.bind (run row27758Orientation.signs 5 0x97647620709460947054)) = box27758_10_gram46_run0 := by decide +kernel

private theorem box27758_10_gram46_run : box27758_10_gram42_right.bind (run row27758Orientation.signs 5 0x97647620709460947054) = box27758_10_gram46_run0 :=
  box27758_10_gram46_run0_eq

private def box27758_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram46_run0 0 0 1 9 (120989943353183) false).map Grid.toRows)
private def box27758_10_gram46_left : Option (Grid 12) := box27758_10_gram46_leftRows.map Grid.ofRows
private theorem box27758_10_gram46_left_eq : splitChild? row27758Orientation.signs box27758_10_gram46_run0 0 0 1 9 (120989943353183) false = box27758_10_gram46_left := by decide +kernel

private def box27758_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram46_run0 0 0 1 9 (120989943353183) true).map Grid.toRows)
private def box27758_10_gram46_right : Option (Grid 12) := box27758_10_gram46_rightRows.map Grid.ofRows
private theorem box27758_10_gram46_right_eq : splitChild? row27758Orientation.signs box27758_10_gram46_run0 0 0 1 9 (120989943353183) true = box27758_10_gram46_right := by decide +kernel

private def box27758_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram46_left.bind (run row27758Orientation.signs 32 0x60a5a085a065a0846574a461a061a84184907620a1657094657497647054a0627591809165407620709460949764705485939053534140317620a49561946094819375914391509195419031))).map Grid.toRows)
private def box27758_10_gram47_run0 : Option (Grid 12) := box27758_10_gram47_run0Rows.map Grid.ofRows
private theorem box27758_10_gram47_run0_eq : (box27758_10_gram46_left.bind (run row27758Orientation.signs 32 0x60a5a085a065a0846574a461a061a84184907620a1657094657497647054a0627591809165407620709460949764705485939053534140317620a49561946094819375914391509195419031)) = box27758_10_gram47_run0 := by decide +kernel

private def box27758_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram47_run0.bind (run row27758Orientation.signs 6 0x60a5a085a065a0846574a461))).map Grid.toRows)
private def box27758_10_gram47_run32 : Option (Grid 12) := box27758_10_gram47_run32Rows.map Grid.ofRows
private theorem box27758_10_gram47_run32_eq : (box27758_10_gram47_run0.bind (run row27758Orientation.signs 6 0x60a5a085a065a0846574a461)) = box27758_10_gram47_run32 := by decide +kernel

private theorem box27758_10_gram47_run : box27758_10_gram46_left.bind (run row27758Orientation.signs 38 0x60a5a085a065a0846574a461a061a84184907620a1657094657497647054a0627591809165407620709460949764705485939053534140317620a49561946094819375914391509195419031) = box27758_10_gram47_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x60a5a085a065a0846574a461a061a84184907620a1657094657497647054a0627591809165407620709460949764705485939053534140317620a49561946094819375914391509195419031 box27758_10_gram47_run0_eq (box27758_10_gram47_run32_eq)

def box27758_10_gram47 : Tree 12 := .close 38 0x60a5a085a065a0846574a461a061a84184907620a1657094657497647054a0627591809165407620709460949764705485939053534140317620a49561946094819375914391509195419031
private theorem box27758_10_gram47_checked : box27758_10_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram47_run (by decide +kernel)

private def box27758_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram46_right.bind (run row27758Orientation.signs 22 0x85baa841a450a495a165a062a0616540a1656094b58485936541534140316194849381934391509195419031))).map Grid.toRows)
private def box27758_10_gram48_run0 : Option (Grid 12) := box27758_10_gram48_run0Rows.map Grid.ofRows
private theorem box27758_10_gram48_run0_eq : (box27758_10_gram46_right.bind (run row27758Orientation.signs 22 0x85baa841a450a495a165a062a0616540a1656094b58485936541534140316194849381934391509195419031)) = box27758_10_gram48_run0 := by decide +kernel

private theorem box27758_10_gram48_run : box27758_10_gram46_right.bind (run row27758Orientation.signs 22 0x85baa841a450a495a165a062a0616540a1656094b58485936541534140316194849381934391509195419031) = box27758_10_gram48_run0 :=
  box27758_10_gram48_run0_eq

def box27758_10_gram48 : Tree 12 := .close 22 0x85baa841a450a495a165a062a0616540a1656094b58485936541534140316194849381934391509195419031
private theorem box27758_10_gram48_checked : box27758_10_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram48_run (by decide +kernel)

def box27758_10_gram46 : Tree 12 := .split 5 0x97647620709460947054 1 9 (120989943353183) box27758_10_gram47 box27758_10_gram48
private theorem box27758_10_gram46_checked : box27758_10_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram46_run box27758_10_gram46_left_eq box27758_10_gram46_right_eq box27758_10_gram47_checked box27758_10_gram48_checked

def box27758_10_gram42 : Tree 12 := .split 7 0x4031758485934391509195419031 4 6 (-84614898436102) box27758_10_gram43 box27758_10_gram46
private theorem box27758_10_gram42_checked : box27758_10_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram42_run box27758_10_gram42_left_eq box27758_10_gram42_right_eq box27758_10_gram43_checked box27758_10_gram46_checked

def box27758_10_gram38 : Tree 12 := .split 0 0x0 1 9 (111338639490784) box27758_10_gram39 box27758_10_gram42
private theorem box27758_10_gram38_checked : box27758_10_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram38_run box27758_10_gram38_left_eq box27758_10_gram38_right_eq box27758_10_gram39_checked box27758_10_gram42_checked

def box27758_10_gram32 : Tree 12 := .split 0 0x0 4 6 (-95818242043254) box27758_10_gram33 box27758_10_gram38
private theorem box27758_10_gram32_checked : box27758_10_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram32_run box27758_10_gram32_left_eq box27758_10_gram32_right_eq box27758_10_gram33_checked box27758_10_gram38_checked

def box27758_10_gram30 : Tree 12 := .split 0 0x0 1 9 (92036031765986) box27758_10_gram31 box27758_10_gram32
theorem box27758_10_gram30_checked : box27758_10_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram30_run box27758_10_gram30_left_eq box27758_10_gram30_right_eq box27758_10_gram31_checked box27758_10_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
