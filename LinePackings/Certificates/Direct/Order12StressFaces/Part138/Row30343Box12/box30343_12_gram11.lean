module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.Bounds

/-! # Gram checks for row 30343 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_12_gram11_run : box30343_12_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_12_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_12_gram1_right

private def box30343_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram1_right 0 0 4 7 (-72665008770827) false).map Grid.toRows)
private def box30343_12_gram11_left : Option (Grid 12) := box30343_12_gram11_leftRows.map Grid.ofRows
private theorem box30343_12_gram11_left_eq : splitChild? row30343Orientation.signs box30343_12_gram1_right 0 0 4 7 (-72665008770827) false = box30343_12_gram11_left := by decide +kernel

private def box30343_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram1_right 0 0 4 7 (-72665008770827) true).map Grid.toRows)
private def box30343_12_gram11_right : Option (Grid 12) := box30343_12_gram11_rightRows.map Grid.ofRows
private theorem box30343_12_gram11_right_eq : splitChild? row30343Orientation.signs box30343_12_gram1_right 0 0 4 7 (-72665008770827) true = box30343_12_gram11_right := by decide +kernel

private def box30343_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram11_left.bind (run row30343Orientation.signs 15 0x74baba7474ba7694ba7474ba64a9a9b4ba7474baba7474baa9b84397ba74))).map Grid.toRows)
private def box30343_12_gram12_run0 : Option (Grid 12) := box30343_12_gram12_run0Rows.map Grid.ofRows
private theorem box30343_12_gram12_run0_eq : (box30343_12_gram11_left.bind (run row30343Orientation.signs 15 0x74baba7474ba7694ba7474ba64a9a9b4ba7474baba7474baa9b84397ba74)) = box30343_12_gram12_run0 := by decide +kernel

private theorem box30343_12_gram12_run : box30343_12_gram11_left.bind (run row30343Orientation.signs 15 0x74baba7474ba7694ba7474ba64a9a9b4ba7474baba7474baa9b84397ba74) = box30343_12_gram12_run0 :=
  box30343_12_gram12_run0_eq

private def box30343_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram12_run0 0 0 1 7 (-111233188375361) false).map Grid.toRows)
private def box30343_12_gram12_left : Option (Grid 12) := box30343_12_gram12_leftRows.map Grid.ofRows
private theorem box30343_12_gram12_left_eq : splitChild? row30343Orientation.signs box30343_12_gram12_run0 0 0 1 7 (-111233188375361) false = box30343_12_gram12_left := by decide +kernel

private def box30343_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram12_run0 0 0 1 7 (-111233188375361) true).map Grid.toRows)
private def box30343_12_gram12_right : Option (Grid 12) := box30343_12_gram12_rightRows.map Grid.ofRows
private theorem box30343_12_gram12_right_eq : splitChild? row30343Orientation.signs box30343_12_gram12_run0 0 0 1 7 (-111233188375361) true = box30343_12_gram12_right := by decide +kernel

private def box30343_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram12_left.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4b694a394b0735471704174ba64a9b6a864a892a6a9b475b495a4a894ba74547174baa9b4a5b475b4ba745471))).map Grid.toRows)
private def box30343_12_gram13_run0 : Option (Grid 12) := box30343_12_gram13_run0Rows.map Grid.ofRows
private theorem box30343_12_gram13_run0_eq : (box30343_12_gram12_left.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4b694a394b0735471704174ba64a9b6a864a892a6a9b475b495a4a894ba74547174baa9b4a5b475b4ba745471)) = box30343_12_gram13_run0 := by decide +kernel

private def box30343_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram13_run0.bind (run row30343Orientation.signs 7 0x75b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_12_gram13_run32 : Option (Grid 12) := box30343_12_gram13_run32Rows.map Grid.ofRows
private theorem box30343_12_gram13_run32_eq : (box30343_12_gram13_run0.bind (run row30343Orientation.signs 7 0x75b4547175b4547175b4547175b4)) = box30343_12_gram13_run32 := by decide +kernel

private theorem box30343_12_gram13_run : box30343_12_gram12_left.bind (run row30343Orientation.signs 39 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4b694a394b0735471704174ba64a9b6a864a892a6a9b475b495a4a894ba74547174baa9b4a5b475b4ba745471) = box30343_12_gram13_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4b694a394b0735471704174ba64a9b6a864a892a6a9b475b495a4a894ba74547174baa9b4a5b475b4ba745471 box30343_12_gram13_run0_eq (box30343_12_gram13_run32_eq)

private def box30343_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram13_run32 0 0 4 7 (-86700261569051) false).map Grid.toRows)
private def box30343_12_gram13_left : Option (Grid 12) := box30343_12_gram13_leftRows.map Grid.ofRows
private theorem box30343_12_gram13_left_eq : splitChild? row30343Orientation.signs box30343_12_gram13_run32 0 0 4 7 (-86700261569051) false = box30343_12_gram13_left := by decide +kernel

private def box30343_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram13_run32 0 0 4 7 (-86700261569051) true).map Grid.toRows)
private def box30343_12_gram13_right : Option (Grid 12) := box30343_12_gram13_rightRows.map Grid.ofRows
private theorem box30343_12_gram13_right_eq : splitChild? row30343Orientation.signs box30343_12_gram13_run32 0 0 4 7 (-86700261569051) true = box30343_12_gram13_right := by decide +kernel

private def box30343_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram13_left.bind (run row30343Orientation.signs 32 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a964a993b843b8b6a876a865a864a853b7b3a73197b387a38742b692a642a6a296b295a9b4a8b497b487b4a5b495b485b475b4b1a491a461a4ba74b174a1745471))).map Grid.toRows)
private def box30343_12_gram14_run0 : Option (Grid 12) := box30343_12_gram14_run0Rows.map Grid.ofRows
private theorem box30343_12_gram14_run0_eq : (box30343_12_gram13_left.bind (run row30343Orientation.signs 32 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a964a993b843b8b6a876a865a864a853b7b3a73197b387a38742b692a642a6a296b295a9b4a8b497b487b4a5b495b485b475b4b1a491a461a4ba74b174a1745471)) = box30343_12_gram14_run0 := by decide +kernel

private def box30343_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram14_run0.bind (run row30343Orientation.signs 32 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a9))).map Grid.toRows)
private def box30343_12_gram14_run32 : Option (Grid 12) := box30343_12_gram14_run32Rows.map Grid.ofRows
private theorem box30343_12_gram14_run32_eq : (box30343_12_gram14_run0.bind (run row30343Orientation.signs 32 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a9)) = box30343_12_gram14_run32 := by decide +kernel

private def box30343_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram14_run32.bind (run row30343Orientation.signs 17 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b3879087))).map Grid.toRows)
private def box30343_12_gram14_run64 : Option (Grid 12) := box30343_12_gram14_run64Rows.map Grid.ofRows
private theorem box30343_12_gram14_run64_eq : (box30343_12_gram14_run32.bind (run row30343Orientation.signs 17 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b3879087)) = box30343_12_gram14_run64 := by decide +kernel

private theorem box30343_12_gram14_run : box30343_12_gram13_left.bind (run row30343Orientation.signs 81 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a964a993b843b8b6a876a865a864a853b7b3a73197b387a38742b692a642a6a296b295a9b4a8b497b487b4a5b495b485b475b4b1a491a461a4ba74b174a1745471) = box30343_12_gram14_run64 :=
  run_from_eq row30343Orientation.signs 32 49 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a964a993b843b8b6a876a865a864a853b7b3a73197b387a38742b692a642a6a296b295a9b4a8b497b487b4a5b495b485b475b4b1a491a461a4ba74b174a1745471 box30343_12_gram14_run0_eq (run_from_eq row30343Orientation.signs 32 17 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a9 box30343_12_gram14_run32_eq (box30343_12_gram14_run64_eq))

def box30343_12_gram14 : Tree 12 := .close 81 0x3261324163214321319061302130321061a993b863b843b8b6a831976097b387908742b621b690a68076a9b497b487b460b4b1a491a4a894b694ba74b174a1746174b25432547093a073b04390626052a0b154714071425190415041403174ba86a964a993b843b8b6a876a865a864a853b7b3a73197b387a38742b692a642a6a296b295a9b4a8b497b487b4a5b495b485b475b4b1a491a461a4ba74b174a1745471
private theorem box30343_12_gram14_checked : box30343_12_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram14_run (by decide +kernel)

private def box30343_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram13_right.bind (run row30343Orientation.signs 32 0x43103197409790a691a4907460747093a07390626052a0b190415041403164a9a3b893b843b876a865a831b73197b387938792a6a296a9b4a8b497b487b4a5b485b491a4ba74b174a1745471))).map Grid.toRows)
private def box30343_12_gram15_run0 : Option (Grid 12) := box30343_12_gram15_run0Rows.map Grid.ofRows
private theorem box30343_12_gram15_run0_eq : (box30343_12_gram13_right.bind (run row30343Orientation.signs 32 0x43103197409790a691a4907460747093a07390626052a0b190415041403164a9a3b893b843b876a865a831b73197b387938792a6a296a9b4a8b497b487b4a5b485b491a4ba74b174a1745471)) = box30343_12_gram15_run0 := by decide +kernel

private def box30343_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram15_run0.bind (run row30343Orientation.signs 6 0x43103197409790a691a49074))).map Grid.toRows)
private def box30343_12_gram15_run32 : Option (Grid 12) := box30343_12_gram15_run32Rows.map Grid.ofRows
private theorem box30343_12_gram15_run32_eq : (box30343_12_gram15_run0.bind (run row30343Orientation.signs 6 0x43103197409790a691a49074)) = box30343_12_gram15_run32 := by decide +kernel

private theorem box30343_12_gram15_run : box30343_12_gram13_right.bind (run row30343Orientation.signs 38 0x43103197409790a691a4907460747093a07390626052a0b190415041403164a9a3b893b843b876a865a831b73197b387938792a6a296a9b4a8b497b487b4a5b485b491a4ba74b174a1745471) = box30343_12_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x43103197409790a691a4907460747093a07390626052a0b190415041403164a9a3b893b843b876a865a831b73197b387938792a6a296a9b4a8b497b487b4a5b485b491a4ba74b174a1745471 box30343_12_gram15_run0_eq (box30343_12_gram15_run32_eq)

def box30343_12_gram15 : Tree 12 := .close 38 0x43103197409790a691a4907460747093a07390626052a0b190415041403164a9a3b893b843b876a865a831b73197b387938792a6a296a9b4a8b497b487b4a5b485b491a4ba74b174a1745471
private theorem box30343_12_gram15_checked : box30343_12_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram15_run (by decide +kernel)

def box30343_12_gram13 : Tree 12 := .split 39 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4b694a394b0735471704174ba64a9b6a864a892a6a9b475b495a4a894ba74547174baa9b4a5b475b4ba745471 4 7 (-86700261569051) box30343_12_gram14 box30343_12_gram15
private theorem box30343_12_gram13_checked : box30343_12_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram13_run box30343_12_gram13_left_eq box30343_12_gram13_right_eq box30343_12_gram14_checked box30343_12_gram15_checked

private def box30343_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram12_right.bind (run row30343Orientation.signs 5 0x918481b481a4a894a174))).map Grid.toRows)
private def box30343_12_gram16_run0 : Option (Grid 12) := box30343_12_gram16_run0Rows.map Grid.ofRows
private theorem box30343_12_gram16_run0_eq : (box30343_12_gram12_right.bind (run row30343Orientation.signs 5 0x918481b481a4a894a174)) = box30343_12_gram16_run0 := by decide +kernel

private theorem box30343_12_gram16_run : box30343_12_gram12_right.bind (run row30343Orientation.signs 5 0x918481b481a4a894a174) = box30343_12_gram16_run0 :=
  box30343_12_gram16_run0_eq

private def box30343_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram16_run0 0 0 4 7 (-86700261569051) false).map Grid.toRows)
private def box30343_12_gram16_left : Option (Grid 12) := box30343_12_gram16_leftRows.map Grid.ofRows
private theorem box30343_12_gram16_left_eq : splitChild? row30343Orientation.signs box30343_12_gram16_run0 0 0 4 7 (-86700261569051) false = box30343_12_gram16_left := by decide +kernel

private def box30343_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram16_run0 0 0 4 7 (-86700261569051) true).map Grid.toRows)
private def box30343_12_gram16_right : Option (Grid 12) := box30343_12_gram16_rightRows.map Grid.ofRows
private theorem box30343_12_gram16_right_eq : splitChild? row30343Orientation.signs box30343_12_gram16_run0 0 0 4 7 (-86700261569051) true = box30343_12_gram16_right := by decide +kernel

private def box30343_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram16_left.bind (run row30343Orientation.signs 32 0x907697b460b476a47064b0437043605250419031403174ba64a993b843b8b6a876a865a864a83197b387a9b497b487b4a5b4a8949184ba7454b170919041403174ba86a993b843b83197b387a9b497b487b481b4ba74b174))).map Grid.toRows)
private def box30343_12_gram17_run0 : Option (Grid 12) := box30343_12_gram17_run0Rows.map Grid.ofRows
private theorem box30343_12_gram17_run0_eq : (box30343_12_gram16_left.bind (run row30343Orientation.signs 32 0x907697b460b476a47064b0437043605250419031403174ba64a993b843b8b6a876a865a864a83197b387a9b497b487b4a5b4a8949184ba7454b170919041403174ba86a993b843b83197b387a9b497b487b481b4ba74b174)) = box30343_12_gram17_run0 := by decide +kernel

private def box30343_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram17_run0.bind (run row30343Orientation.signs 12 0x907697b460b476a47064b0437043605250419031403174ba))).map Grid.toRows)
private def box30343_12_gram17_run32 : Option (Grid 12) := box30343_12_gram17_run32Rows.map Grid.ofRows
private theorem box30343_12_gram17_run32_eq : (box30343_12_gram17_run0.bind (run row30343Orientation.signs 12 0x907697b460b476a47064b0437043605250419031403174ba)) = box30343_12_gram17_run32 := by decide +kernel

private theorem box30343_12_gram17_run : box30343_12_gram16_left.bind (run row30343Orientation.signs 44 0x907697b460b476a47064b0437043605250419031403174ba64a993b843b8b6a876a865a864a83197b387a9b497b487b4a5b4a8949184ba7454b170919041403174ba86a993b843b83197b387a9b497b487b481b4ba74b174) = box30343_12_gram17_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x907697b460b476a47064b0437043605250419031403174ba64a993b843b8b6a876a865a864a83197b387a9b497b487b4a5b4a8949184ba7454b170919041403174ba86a993b843b83197b387a9b497b487b481b4ba74b174 box30343_12_gram17_run0_eq (box30343_12_gram17_run32_eq)

def box30343_12_gram17 : Tree 12 := .close 44 0x907697b460b476a47064b0437043605250419031403174ba64a993b843b8b6a876a865a864a83197b387a9b497b487b4a5b4a8949184ba7454b170919041403174ba86a993b843b83197b387a9b497b487b481b4ba74b174
private theorem box30343_12_gram17_checked : box30343_12_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram17_run (by decide +kernel)

private def box30343_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram16_right.bind (run row30343Orientation.signs 32 0x504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b864a831b73197b387a9b497b487b475b4b1a4ba745471))).map Grid.toRows)
private def box30343_12_gram18_run0 : Option (Grid 12) := box30343_12_gram18_run0Rows.map Grid.ofRows
private theorem box30343_12_gram18_run0_eq : (box30343_12_gram16_right.bind (run row30343Orientation.signs 32 0x504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b864a831b73197b387a9b497b487b475b4b1a4ba745471)) = box30343_12_gram18_run0 := by decide +kernel

private theorem box30343_12_gram18_run : box30343_12_gram16_right.bind (run row30343Orientation.signs 32 0x504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b864a831b73197b387a9b497b487b475b4b1a4ba745471) = box30343_12_gram18_run0 :=
  box30343_12_gram18_run0_eq

def box30343_12_gram18 : Tree 12 := .close 32 0x504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b864a831b73197b387a9b497b487b475b4b1a4ba745471
private theorem box30343_12_gram18_checked : box30343_12_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram18_run (by decide +kernel)

def box30343_12_gram16 : Tree 12 := .split 5 0x918481b481a4a894a174 4 7 (-86700261569051) box30343_12_gram17 box30343_12_gram18
private theorem box30343_12_gram16_checked : box30343_12_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram16_run box30343_12_gram16_left_eq box30343_12_gram16_right_eq box30343_12_gram17_checked box30343_12_gram18_checked

def box30343_12_gram12 : Tree 12 := .split 15 0x74baba7474ba7694ba7474ba64a9a9b4ba7474baba7474baa9b84397ba74 1 7 (-111233188375361) box30343_12_gram13 box30343_12_gram16
private theorem box30343_12_gram12_checked : box30343_12_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram12_run box30343_12_gram12_left_eq box30343_12_gram12_right_eq box30343_12_gram13_checked box30343_12_gram16_checked

private def box30343_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram11_right.bind (run row30343Orientation.signs 13 0x75b4547153b775b4547175b4547175b45471b38787b475b48794))).map Grid.toRows)
private def box30343_12_gram19_run0 : Option (Grid 12) := box30343_12_gram19_run0Rows.map Grid.ofRows
private theorem box30343_12_gram19_run0_eq : (box30343_12_gram11_right.bind (run row30343Orientation.signs 13 0x75b4547153b775b4547175b4547175b45471b38787b475b48794)) = box30343_12_gram19_run0 := by decide +kernel

private theorem box30343_12_gram19_run : box30343_12_gram11_right.bind (run row30343Orientation.signs 13 0x75b4547153b775b4547175b4547175b45471b38787b475b48794) = box30343_12_gram19_run0 :=
  box30343_12_gram19_run0_eq

private def box30343_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram19_run0 0 0 1 7 (-111233188375361) false).map Grid.toRows)
private def box30343_12_gram19_left : Option (Grid 12) := box30343_12_gram19_leftRows.map Grid.ofRows
private theorem box30343_12_gram19_left_eq : splitChild? row30343Orientation.signs box30343_12_gram19_run0 0 0 1 7 (-111233188375361) false = box30343_12_gram19_left := by decide +kernel

private def box30343_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram19_run0 0 0 1 7 (-111233188375361) true).map Grid.toRows)
private def box30343_12_gram19_right : Option (Grid 12) := box30343_12_gram19_rightRows.map Grid.ofRows
private theorem box30343_12_gram19_right_eq : splitChild? row30343Orientation.signs box30343_12_gram19_run0 0 0 1 7 (-111233188375361) true = box30343_12_gram19_right := by decide +kernel

private def box30343_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram19_left.bind (run row30343Orientation.signs 13 0x81b9754175b491b4b154547175b4547175b4b174547140717541))).map Grid.toRows)
private def box30343_12_gram20_run0 : Option (Grid 12) := box30343_12_gram20_run0Rows.map Grid.ofRows
private theorem box30343_12_gram20_run0_eq : (box30343_12_gram19_left.bind (run row30343Orientation.signs 13 0x81b9754175b491b4b154547175b4547175b4b174547140717541)) = box30343_12_gram20_run0 := by decide +kernel

private theorem box30343_12_gram20_run : box30343_12_gram19_left.bind (run row30343Orientation.signs 13 0x81b9754175b491b4b154547175b4547175b4b174547140717541) = box30343_12_gram20_run0 :=
  box30343_12_gram20_run0_eq

private def box30343_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram20_run0 0 0 4 7 (-49626585127643) false).map Grid.toRows)
private def box30343_12_gram20_left : Option (Grid 12) := box30343_12_gram20_leftRows.map Grid.ofRows
private theorem box30343_12_gram20_left_eq : splitChild? row30343Orientation.signs box30343_12_gram20_run0 0 0 4 7 (-49626585127643) false = box30343_12_gram20_left := by decide +kernel

private def box30343_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram20_run0 0 0 4 7 (-49626585127643) true).map Grid.toRows)
private def box30343_12_gram20_right : Option (Grid 12) := box30343_12_gram20_rightRows.map Grid.ofRows
private theorem box30343_12_gram20_right_eq : splitChild? row30343Orientation.signs box30343_12_gram20_run0 0 0 4 7 (-49626585127643) true = box30343_12_gram20_right := by decide +kernel

private def box30343_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram20_left.bind (run row30343Orientation.signs 32 0x431040983197409790a680a691a4a8946052a081408165a85087a9b4a5b485b475b4a1b481b4b15470838073a0b15471a0418031a9b893b843b831b73197b387a8b497b487b475b491b481b4ba74b174a174b154b07354717041))).map Grid.toRows)
private def box30343_12_gram21_run0 : Option (Grid 12) := box30343_12_gram21_run0Rows.map Grid.ofRows
private theorem box30343_12_gram21_run0_eq : (box30343_12_gram20_left.bind (run row30343Orientation.signs 32 0x431040983197409790a680a691a4a8946052a081408165a85087a9b4a5b485b475b4a1b481b4b15470838073a0b15471a0418031a9b893b843b831b73197b387a8b497b487b475b491b481b4ba74b174a174b154b07354717041)) = box30343_12_gram21_run0 := by decide +kernel

private def box30343_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram21_run0.bind (run row30343Orientation.signs 13 0x431040983197409790a680a691a4a8946052a081408165a85087))).map Grid.toRows)
private def box30343_12_gram21_run32 : Option (Grid 12) := box30343_12_gram21_run32Rows.map Grid.ofRows
private theorem box30343_12_gram21_run32_eq : (box30343_12_gram21_run0.bind (run row30343Orientation.signs 13 0x431040983197409790a680a691a4a8946052a081408165a85087)) = box30343_12_gram21_run32 := by decide +kernel

private theorem box30343_12_gram21_run : box30343_12_gram20_left.bind (run row30343Orientation.signs 45 0x431040983197409790a680a691a4a8946052a081408165a85087a9b4a5b485b475b4a1b481b4b15470838073a0b15471a0418031a9b893b843b831b73197b387a8b497b487b475b491b481b4ba74b174a174b154b07354717041) = box30343_12_gram21_run32 :=
  run_from_eq row30343Orientation.signs 32 13 0x431040983197409790a680a691a4a8946052a081408165a85087a9b4a5b485b475b4a1b481b4b15470838073a0b15471a0418031a9b893b843b831b73197b387a8b497b487b475b491b481b4ba74b174a174b154b07354717041 box30343_12_gram21_run0_eq (box30343_12_gram21_run32_eq)

def box30343_12_gram21 : Tree 12 := .close 45 0x431040983197409790a680a691a4a8946052a081408165a85087a9b4a5b485b475b4a1b481b4b15470838073a0b15471a0418031a9b893b843b831b73197b387a8b497b487b475b491b481b4ba74b174a174b154b07354717041
private theorem box30343_12_gram21_checked : box30343_12_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram21_run (by decide +kernel)

private def box30343_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541))).map Grid.toRows)
private def box30343_12_gram22_run0 : Option (Grid 12) := box30343_12_gram22_run0Rows.map Grid.ofRows
private theorem box30343_12_gram22_run0_eq : (box30343_12_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541)) = box30343_12_gram22_run0 := by decide +kernel

private theorem box30343_12_gram22_run : box30343_12_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541) = box30343_12_gram22_run0 :=
  box30343_12_gram22_run0_eq

def box30343_12_gram22 : Tree 12 := .close 3 0x754154b77541
private theorem box30343_12_gram22_checked : box30343_12_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram22_run (by decide +kernel)

def box30343_12_gram20 : Tree 12 := .split 13 0x81b9754175b491b4b154547175b4547175b4b174547140717541 4 7 (-49626585127643) box30343_12_gram21 box30343_12_gram22
private theorem box30343_12_gram20_checked : box30343_12_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram20_run box30343_12_gram20_left_eq box30343_12_gram20_right_eq box30343_12_gram21_checked box30343_12_gram22_checked

private def box30343_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471))).map Grid.toRows)
private def box30343_12_gram23_run0 : Option (Grid 12) := box30343_12_gram23_run0Rows.map Grid.ofRows
private theorem box30343_12_gram23_run0_eq : (box30343_12_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471)) = box30343_12_gram23_run0 := by decide +kernel

private theorem box30343_12_gram23_run : box30343_12_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471) = box30343_12_gram23_run0 :=
  box30343_12_gram23_run0_eq

private def box30343_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram23_run0 0 0 4 7 (-49626585127643) false).map Grid.toRows)
private def box30343_12_gram23_left : Option (Grid 12) := box30343_12_gram23_leftRows.map Grid.ofRows
private theorem box30343_12_gram23_left_eq : splitChild? row30343Orientation.signs box30343_12_gram23_run0 0 0 4 7 (-49626585127643) false = box30343_12_gram23_left := by decide +kernel

private def box30343_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram23_run0 0 0 4 7 (-49626585127643) true).map Grid.toRows)
private def box30343_12_gram23_right : Option (Grid 12) := box30343_12_gram23_rightRows.map Grid.ofRows
private theorem box30343_12_gram23_right_eq : splitChild? row30343Orientation.signs box30343_12_gram23_run0 0 0 4 7 (-49626585127643) true = box30343_12_gram23_right := by decide +kernel

private def box30343_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram23_left.bind (run row30343Orientation.signs 32 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b49174807350435062605254714071704150414031a9b893b863b843b8b6a865a8539781973197b3875387a8b497b487b4a5b495b485b475b491b461a4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_12_gram24_run0 : Option (Grid 12) := box30343_12_gram24_run0Rows.map Grid.ofRows
private theorem box30343_12_gram24_run0_eq : (box30343_12_gram23_left.bind (run row30343Orientation.signs 32 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b49174807350435062605254714071704150414031a9b893b863b843b8b6a865a8539781973197b3875387a8b497b487b4a5b495b485b475b491b461a4ba74b174a174b1545471)) = box30343_12_gram24_run0 := by decide +kernel

private def box30343_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram24_run0.bind (run row30343Orientation.signs 32 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b4917480735043))).map Grid.toRows)
private def box30343_12_gram24_run32 : Option (Grid 12) := box30343_12_gram24_run32Rows.map Grid.ofRows
private theorem box30343_12_gram24_run32_eq : (box30343_12_gram24_run0.bind (run row30343Orientation.signs 32 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b4917480735043)) = box30343_12_gram24_run32 := by decide +kernel

private def box30343_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram24_run32.bind (run row30343Orientation.signs 3 0xa086a8946084))).map Grid.toRows)
private def box30343_12_gram24_run64 : Option (Grid 12) := box30343_12_gram24_run64Rows.map Grid.ofRows
private theorem box30343_12_gram24_run64_eq : (box30343_12_gram24_run32.bind (run row30343Orientation.signs 3 0xa086a8946084)) = box30343_12_gram24_run64 := by decide +kernel

private theorem box30343_12_gram24_run : box30343_12_gram23_left.bind (run row30343Orientation.signs 67 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b49174807350435062605254714071704150414031a9b893b863b843b8b6a865a8539781973197b3875387a8b497b487b4a5b495b485b475b491b461a4ba74b174a174b1545471) = box30343_12_gram24_run64 :=
  run_from_eq row30343Orientation.signs 32 35 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b49174807350435062605254714071704150414031a9b893b863b843b8b6a865a8539781973197b3875387a8b497b487b4a5b495b485b475b491b461a4ba74b174a174b1545471 box30343_12_gram24_run0_eq (run_from_eq row30343Orientation.signs 32 3 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b4917480735043 box30343_12_gram24_run32_eq (box30343_12_gram24_run64_eq))

def box30343_12_gram24 : Tree 12 := .close 67 0xa086a8946084a074a054708350834083807350626052a081547180617051a041403161306310531064a961a965a861a853973197a9b4a5b495b485b475b481b49174807350435062605254714071704150414031a9b893b863b843b8b6a865a8539781973197b3875387a8b497b487b4a5b495b485b475b491b461a4ba74b174a174b1545471
private theorem box30343_12_gram24_checked : box30343_12_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram24_run (by decide +kernel)

private def box30343_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram23_right.bind (run row30343Orientation.signs 32 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310319785b475b481b49184b154807350435471a041403193b843b8b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071))).map Grid.toRows)
private def box30343_12_gram25_run0 : Option (Grid 12) := box30343_12_gram25_run0Rows.map Grid.ofRows
private theorem box30343_12_gram25_run0_eq : (box30343_12_gram23_right.bind (run row30343Orientation.signs 32 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310319785b475b481b49184b154807350435471a041403193b843b8b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071)) = box30343_12_gram25_run0 := by decide +kernel

private def box30343_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram25_run0.bind (run row30343Orientation.signs 27 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310))).map Grid.toRows)
private def box30343_12_gram25_run32 : Option (Grid 12) := box30343_12_gram25_run32Rows.map Grid.ofRows
private theorem box30343_12_gram25_run32_eq : (box30343_12_gram25_run0.bind (run row30343Orientation.signs 27 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310)) = box30343_12_gram25_run32 := by decide +kernel

private theorem box30343_12_gram25_run : box30343_12_gram23_right.bind (run row30343Orientation.signs 59 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310319785b475b481b49184b154807350435471a041403193b843b8b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071) = box30343_12_gram25_run32 :=
  run_from_eq row30343Orientation.signs 32 27 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310319785b475b481b49184b154807350435471a041403193b843b8b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071 box30343_12_gram25_run0_eq (box30343_12_gram25_run32_eq)

def box30343_12_gram25 : Tree 12 := .close 59 0x5062508165a860a85087a085a5b485b4a57450748054709375839083857380738753504390b140b1a081408154718071b05170515310319785b475b481b49184b154807350435471a041403193b843b8b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071
private theorem box30343_12_gram25_checked : box30343_12_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram25_run (by decide +kernel)

def box30343_12_gram23 : Tree 12 := .split 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471 4 7 (-49626585127643) box30343_12_gram24 box30343_12_gram25
private theorem box30343_12_gram23_checked : box30343_12_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram23_run box30343_12_gram23_left_eq box30343_12_gram23_right_eq box30343_12_gram24_checked box30343_12_gram25_checked

def box30343_12_gram19 : Tree 12 := .split 13 0x75b4547153b775b4547175b4547175b45471b38787b475b48794 1 7 (-111233188375361) box30343_12_gram20 box30343_12_gram23
private theorem box30343_12_gram19_checked : box30343_12_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram19_run box30343_12_gram19_left_eq box30343_12_gram19_right_eq box30343_12_gram20_checked box30343_12_gram23_checked

def box30343_12_gram11 : Tree 12 := .split 0 0x0 4 7 (-72665008770827) box30343_12_gram12 box30343_12_gram19
theorem box30343_12_gram11_checked : box30343_12_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram11_run box30343_12_gram11_left_eq box30343_12_gram11_right_eq box30343_12_gram12_checked box30343_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
