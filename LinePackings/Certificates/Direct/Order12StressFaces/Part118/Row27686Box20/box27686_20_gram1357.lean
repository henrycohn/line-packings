module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1356_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram1357_run0 : Option (Grid 12) := box27686_20_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1357_run0_eq : (box27686_20_gram1356_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1357_run0 := by decide +kernel

private theorem box27686_20_gram1357_run : box27686_20_gram1356_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1357_run0 :=
  box27686_20_gram1357_run0_eq

private def box27686_20_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1357_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram1357_left : Option (Grid 12) := box27686_20_gram1357_leftRows.map Grid.ofRows
private theorem box27686_20_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1357_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1357_left := by decide +kernel

private def box27686_20_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1357_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram1357_right : Option (Grid 12) := box27686_20_gram1357_rightRows.map Grid.ofRows
private theorem box27686_20_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1357_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1357_right := by decide +kernel

private def box27686_20_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1357_left.bind (run row27686Orientation.signs 12 0x21303210a27321737132a371213032102173213032102173))).map Grid.toRows)
private def box27686_20_gram1358_run0 : Option (Grid 12) := box27686_20_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1358_run0_eq : (box27686_20_gram1357_left.bind (run row27686Orientation.signs 12 0x21303210a27321737132a371213032102173213032102173)) = box27686_20_gram1358_run0 := by decide +kernel

private theorem box27686_20_gram1358_run : box27686_20_gram1357_left.bind (run row27686Orientation.signs 12 0x21303210a27321737132a371213032102173213032102173) = box27686_20_gram1358_run0 :=
  box27686_20_gram1358_run0_eq

private def box27686_20_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1358_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1358_left : Option (Grid 12) := box27686_20_gram1358_leftRows.map Grid.ofRows
private theorem box27686_20_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1358_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1358_left := by decide +kernel

private def box27686_20_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1358_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1358_right : Option (Grid 12) := box27686_20_gram1358_rightRows.map Grid.ofRows
private theorem box27686_20_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1358_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1358_right := by decide +kernel

private def box27686_20_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1358_left.bind (run row27686Orientation.signs 7 0x9140403143a761a587a1a471a621))).map Grid.toRows)
private def box27686_20_gram1359_run0 : Option (Grid 12) := box27686_20_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1359_run0_eq : (box27686_20_gram1358_left.bind (run row27686Orientation.signs 7 0x9140403143a761a587a1a471a621)) = box27686_20_gram1359_run0 := by decide +kernel

private theorem box27686_20_gram1359_run : box27686_20_gram1358_left.bind (run row27686Orientation.signs 7 0x9140403143a761a587a1a471a621) = box27686_20_gram1359_run0 :=
  box27686_20_gram1359_run0_eq

private def box27686_20_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1359_run0 0 0 1 7 (-38255042430315) false).map Grid.toRows)
private def box27686_20_gram1359_left : Option (Grid 12) := box27686_20_gram1359_leftRows.map Grid.ofRows
private theorem box27686_20_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1359_run0 0 0 1 7 (-38255042430315) false = box27686_20_gram1359_left := by decide +kernel

private def box27686_20_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1359_run0 0 0 1 7 (-38255042430315) true).map Grid.toRows)
private def box27686_20_gram1359_right : Option (Grid 12) := box27686_20_gram1359_rightRows.map Grid.ofRows
private theorem box27686_20_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1359_run0 0 0 1 7 (-38255042430315) true = box27686_20_gram1359_right := by decide +kernel

private def box27686_20_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1359_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731984084a7617587a380a3a073914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_20_gram1360_run0 : Option (Grid 12) := box27686_20_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1360_run0_eq : (box27686_20_gram1359_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731984084a7617587a380a3a073914375a1a471a371437170317621)) = box27686_20_gram1360_run0 := by decide +kernel

private theorem box27686_20_gram1360_run : box27686_20_gram1359_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69671867163719731984084a7617587a380a3a073914375a1a471a371437170317621) = box27686_20_gram1360_run0 :=
  box27686_20_gram1360_run0_eq

def box27686_20_gram1360 : Tree 12 := .close 21 0x63b996b8b39898b69671867163719731984084a7617587a380a3a073914375a1a471a371437170317621
private theorem box27686_20_gram1360_checked : box27686_20_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1359_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1360_run (by decide +kernel)

private def box27686_20_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1359_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a38573985395434372967185715471a3715371437197314231a6217621a3217321213032106175957487a3a2732173914375a15471a371437197317621))).map Grid.toRows)
private def box27686_20_gram1361_run0 : Option (Grid 12) := box27686_20_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1361_run0_eq : (box27686_20_gram1359_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a38573985395434372967185715471a3715371437197314231a6217621a3217321213032106175957487a3a2732173914375a15471a371437197317621)) = box27686_20_gram1361_run0 := by decide +kernel

private def box27686_20_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1361_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b686a56375))).map Grid.toRows)
private def box27686_20_gram1361_run32 : Option (Grid 12) := box27686_20_gram1361_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1361_run32_eq : (box27686_20_gram1361_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b686a56375)) = box27686_20_gram1361_run32 := by decide +kernel

private theorem box27686_20_gram1361_run : box27686_20_gram1359_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b686a5637585a375a38573985395434372967185715471a3715371437197314231a6217621a3217321213032106175957487a3a2732173914375a15471a371437197317621) = box27686_20_gram1361_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b686a5637585a375a38573985395434372967185715471a3715371437197314231a6217621a3217321213032106175957487a3a2732173914375a15471a371437197317621 box27686_20_gram1361_run0_eq (box27686_20_gram1361_run32_eq)

def box27686_20_gram1361 : Tree 12 := .close 38 0x63b996b8b39898b686a5637585a375a38573985395434372967185715471a3715371437197314231a6217621a3217321213032106175957487a3a2732173914375a15471a371437197317621
private theorem box27686_20_gram1361_checked : box27686_20_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1359_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1361_run (by decide +kernel)

def box27686_20_gram1359 : Tree 12 := .split 7 0x9140403143a761a587a1a471a621 1 7 (-38255042430315) box27686_20_gram1360 box27686_20_gram1361
private theorem box27686_20_gram1359_checked : box27686_20_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1358_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1359_run box27686_20_gram1359_left_eq box27686_20_gram1359_right_eq box27686_20_gram1360_checked box27686_20_gram1361_checked

private def box27686_20_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1358_right.bind (run row27686Orientation.signs 14 0xb162914061a54031a62143a761a575a3b783a27387a1a471a371a621))).map Grid.toRows)
private def box27686_20_gram1362_run0 : Option (Grid 12) := box27686_20_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1362_run0_eq : (box27686_20_gram1358_right.bind (run row27686Orientation.signs 14 0xb162914061a54031a62143a761a575a3b783a27387a1a471a371a621)) = box27686_20_gram1362_run0 := by decide +kernel

private theorem box27686_20_gram1362_run : box27686_20_gram1358_right.bind (run row27686Orientation.signs 14 0xb162914061a54031a62143a761a575a3b783a27387a1a471a371a621) = box27686_20_gram1362_run0 :=
  box27686_20_gram1362_run0_eq

private def box27686_20_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1362_run0 0 0 1 7 (-38255042430315) false).map Grid.toRows)
private def box27686_20_gram1362_left : Option (Grid 12) := box27686_20_gram1362_leftRows.map Grid.ofRows
private theorem box27686_20_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1362_run0 0 0 1 7 (-38255042430315) false = box27686_20_gram1362_left := by decide +kernel

private def box27686_20_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1362_run0 0 0 1 7 (-38255042430315) true).map Grid.toRows)
private def box27686_20_gram1362_right : Option (Grid 12) := box27686_20_gram1362_rightRows.map Grid.ofRows
private theorem box27686_20_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1362_run0 0 0 1 7 (-38255042430315) true = box27686_20_gram1362_right := by decide +kernel

private def box27686_20_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1362_left.bind (run row27686Orientation.signs 24 0xb17661a5b764b493b193b781b3719140b176b7814031a621b79487a3b193a273914364a1a4716471a371437197317621))).map Grid.toRows)
private def box27686_20_gram1363_run0 : Option (Grid 12) := box27686_20_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1363_run0_eq : (box27686_20_gram1362_left.bind (run row27686Orientation.signs 24 0xb17661a5b764b493b193b781b3719140b176b7814031a621b79487a3b193a273914364a1a4716471a371437197317621)) = box27686_20_gram1363_run0 := by decide +kernel

private theorem box27686_20_gram1363_run : box27686_20_gram1362_left.bind (run row27686Orientation.signs 24 0xb17661a5b764b493b193b781b3719140b176b7814031a621b79487a3b193a273914364a1a4716471a371437197317621) = box27686_20_gram1363_run0 :=
  box27686_20_gram1363_run0_eq

def box27686_20_gram1363 : Tree 12 := .close 24 0xb17661a5b764b493b193b781b3719140b176b7814031a621b79487a3b193a273914364a1a4716471a371437197317621
private theorem box27686_20_gram1363_checked : box27686_20_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1362_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1363_run (by decide +kernel)

private def box27686_20_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1362_right.bind (run row27686Orientation.signs 32 0x81b6617575a3b193914343727132b3818671a3715371437142317621732121303210b1766175b79487a375a3b193217391437632a37163715371437197317621))).map Grid.toRows)
private def box27686_20_gram1364_run0 : Option (Grid 12) := box27686_20_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1364_run0_eq : (box27686_20_gram1362_right.bind (run row27686Orientation.signs 32 0x81b6617575a3b193914343727132b3818671a3715371437142317621732121303210b1766175b79487a375a3b193217391437632a37163715371437197317621)) = box27686_20_gram1364_run0 := by decide +kernel

private theorem box27686_20_gram1364_run : box27686_20_gram1362_right.bind (run row27686Orientation.signs 32 0x81b6617575a3b193914343727132b3818671a3715371437142317621732121303210b1766175b79487a375a3b193217391437632a37163715371437197317621) = box27686_20_gram1364_run0 :=
  box27686_20_gram1364_run0_eq

def box27686_20_gram1364 : Tree 12 := .close 32 0x81b6617575a3b193914343727132b3818671a3715371437142317621732121303210b1766175b79487a375a3b193217391437632a37163715371437197317621
private theorem box27686_20_gram1364_checked : box27686_20_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1362_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1364_run (by decide +kernel)

def box27686_20_gram1362 : Tree 12 := .split 14 0xb162914061a54031a62143a761a575a3b783a27387a1a471a371a621 1 7 (-38255042430315) box27686_20_gram1363 box27686_20_gram1364
private theorem box27686_20_gram1362_checked : box27686_20_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1358_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1362_run box27686_20_gram1362_left_eq box27686_20_gram1362_right_eq box27686_20_gram1363_checked box27686_20_gram1364_checked

def box27686_20_gram1358 : Tree 12 := .split 12 0x21303210a27321737132a371213032102173213032102173 1 10 (127298699148774) box27686_20_gram1359 box27686_20_gram1362
private theorem box27686_20_gram1358_checked : box27686_20_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1357_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1358_run box27686_20_gram1358_left_eq box27686_20_gram1358_right_eq box27686_20_gram1359_checked box27686_20_gram1362_checked

private def box27686_20_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1357_right.bind (run row27686Orientation.signs 7 0x2130321061a5a62143a7a2732173))).map Grid.toRows)
private def box27686_20_gram1365_run0 : Option (Grid 12) := box27686_20_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1365_run0_eq : (box27686_20_gram1357_right.bind (run row27686Orientation.signs 7 0x2130321061a5a62143a7a2732173)) = box27686_20_gram1365_run0 := by decide +kernel

private theorem box27686_20_gram1365_run : box27686_20_gram1357_right.bind (run row27686Orientation.signs 7 0x2130321061a5a62143a7a2732173) = box27686_20_gram1365_run0 :=
  box27686_20_gram1365_run0_eq

private def box27686_20_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1365_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1365_left : Option (Grid 12) := box27686_20_gram1365_leftRows.map Grid.ofRows
private theorem box27686_20_gram1365_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1365_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1365_left := by decide +kernel

private def box27686_20_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1365_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1365_right : Option (Grid 12) := box27686_20_gram1365_rightRows.map Grid.ofRows
private theorem box27686_20_gram1365_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1365_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1365_right := by decide +kernel

private def box27686_20_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1365_left.bind (run row27686Orientation.signs 7 0x9731914040319143437170317621))).map Grid.toRows)
private def box27686_20_gram1366_run0 : Option (Grid 12) := box27686_20_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1366_run0_eq : (box27686_20_gram1365_left.bind (run row27686Orientation.signs 7 0x9731914040319143437170317621)) = box27686_20_gram1366_run0 := by decide +kernel

private theorem box27686_20_gram1366_run : box27686_20_gram1365_left.bind (run row27686Orientation.signs 7 0x9731914040319143437170317621) = box27686_20_gram1366_run0 :=
  box27686_20_gram1366_run0_eq

private def box27686_20_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1366_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1366_left : Option (Grid 12) := box27686_20_gram1366_leftRows.map Grid.ofRows
private theorem box27686_20_gram1366_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1366_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1366_left := by decide +kernel

private def box27686_20_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1366_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1366_right : Option (Grid 12) := box27686_20_gram1366_rightRows.map Grid.ofRows
private theorem box27686_20_gram1366_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1366_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1366_right := by decide +kernel

private def box27686_20_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1366_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621984086b996b898b661a582a38273817380739143967186714031a621984084a743a7617587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1367_run0 : Option (Grid 12) := box27686_20_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1367_run0_eq : (box27686_20_gram1366_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621984086b996b898b661a582a38273817380739143967186714031a621984084a743a7617587a380a3a273a073807387a175a1a471a371)) = box27686_20_gram1367_run0 := by decide +kernel

private def box27686_20_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1367_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_20_gram1367_run32 : Option (Grid 12) := box27686_20_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1367_run32_eq : (box27686_20_gram1367_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_20_gram1367_run32 := by decide +kernel

private theorem box27686_20_gram1367_run : box27686_20_gram1366_left.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69671637197318621984086b996b898b661a582a38273817380739143967186714031a621984084a743a7617587a380a3a273a073807387a175a1a471a371) = box27686_20_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69671637197318621984086b996b898b661a582a38273817380739143967186714031a621984084a743a7617587a380a3a273a073807387a175a1a471a371 box27686_20_gram1367_run0_eq (box27686_20_gram1367_run32_eq)

def box27686_20_gram1367 : Tree 12 := .close 35 0x63b996b8b39898b69671637197318621984086b996b898b661a582a38273817380739143967186714031a621984084a743a7617587a380a3a273a073807387a175a1a471a371
private theorem box27686_20_gram1367_checked : box27686_20_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1366_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1367_run (by decide +kernel)

private def box27686_20_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1366_right.bind (run row27686Orientation.signs 5 0x5471537187a175a1a471))).map Grid.toRows)
private def box27686_20_gram1368_run0 : Option (Grid 12) := box27686_20_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1368_run0_eq : (box27686_20_gram1366_right.bind (run row27686Orientation.signs 5 0x5471537187a175a1a471)) = box27686_20_gram1368_run0 := by decide +kernel

private theorem box27686_20_gram1368_run : box27686_20_gram1366_right.bind (run row27686Orientation.signs 5 0x5471537187a175a1a471) = box27686_20_gram1368_run0 :=
  box27686_20_gram1368_run0_eq

private def box27686_20_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1368_run0 0 0 3 7 (35407152952787) false).map Grid.toRows)
private def box27686_20_gram1368_left : Option (Grid 12) := box27686_20_gram1368_leftRows.map Grid.ofRows
private theorem box27686_20_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1368_run0 0 0 3 7 (35407152952787) false = box27686_20_gram1368_left := by decide +kernel

private def box27686_20_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1368_run0 0 0 3 7 (35407152952787) true).map Grid.toRows)
private def box27686_20_gram1368_right : Option (Grid 12) := box27686_20_gram1368_rightRows.map Grid.ofRows
private theorem box27686_20_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1368_run0 0 0 3 7 (35407152952787) true = box27686_20_gram1368_right := by decide +kernel

private def box27686_20_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1368_left.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b193b7837632b781321063b9b39898b698539543b1629671973186217621632191402130321061a5b1938573827381732173914382a14031a6212130321043a7b794957487a3a2732173a37153714371))).map Grid.toRows)
private def box27686_20_gram1369_run0 : Option (Grid 12) := box27686_20_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1369_run0_eq : (box27686_20_gram1368_left.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b193b7837632b781321063b9b39898b698539543b1629671973186217621632191402130321061a5b1938573827381732173914382a14031a6212130321043a7b794957487a3a2732173a37153714371)) = box27686_20_gram1369_run0 := by decide +kernel

private def box27686_20_gram1369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1369_run0.bind (run row27686Orientation.signs 12 0x81b6b176617575a3b193b7837632b781321063b9b39898b6))).map Grid.toRows)
private def box27686_20_gram1369_run32 : Option (Grid 12) := box27686_20_gram1369_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1369_run32_eq : (box27686_20_gram1369_run0.bind (run row27686Orientation.signs 12 0x81b6b176617575a3b193b7837632b781321063b9b39898b6)) = box27686_20_gram1369_run32 := by decide +kernel

private theorem box27686_20_gram1369_run : box27686_20_gram1368_left.bind (run row27686Orientation.signs 44 0x81b6b176617575a3b193b7837632b781321063b9b39898b698539543b1629671973186217621632191402130321061a5b1938573827381732173914382a14031a6212130321043a7b794957487a3a2732173a37153714371) = box27686_20_gram1369_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81b6b176617575a3b193b7837632b781321063b9b39898b698539543b1629671973186217621632191402130321061a5b1938573827381732173914382a14031a6212130321043a7b794957487a3a2732173a37153714371 box27686_20_gram1369_run0_eq (box27686_20_gram1369_run32_eq)

def box27686_20_gram1369 : Tree 12 := .close 44 0x81b6b176617575a3b193b7837632b781321063b9b39898b698539543b1629671973186217621632191402130321061a5b1938573827381732173914382a14031a6212130321043a7b794957487a3a2732173a37153714371
private theorem box27686_20_gram1369_checked : box27686_20_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1368_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1369_run (by decide +kernel)

private def box27686_20_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1368_right.bind (run row27686Orientation.signs 32 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b39898b661a582732173985396719731a6218621762191402130321061a58573a2738273817395439143904382a14031a6212130321043a7957487a3a2732173a371))).map Grid.toRows)
private def box27686_20_gram1370_run0 : Option (Grid 12) := box27686_20_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1370_run0_eq : (box27686_20_gram1368_right.bind (run row27686Orientation.signs 32 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b39898b661a582732173985396719731a6218621762191402130321061a58573a2738273817395439143904382a14031a6212130321043a7957487a3a2732173a371)) = box27686_20_gram1370_run0 := by decide +kernel

private def box27686_20_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1370_run0.bind (run row27686Orientation.signs 19 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b398))).map Grid.toRows)
private def box27686_20_gram1370_run32 : Option (Grid 12) := box27686_20_gram1370_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1370_run32_eq : (box27686_20_gram1370_run0.bind (run row27686Orientation.signs 19 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b398)) = box27686_20_gram1370_run32 := by decide +kernel

private theorem box27686_20_gram1370_run : box27686_20_gram1368_right.bind (run row27686Orientation.signs 51 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b39898b661a582732173985396719731a6218621762191402130321061a58573a2738273817395439143904382a14031a6212130321043a7957487a3a2732173a371) = box27686_20_gram1370_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b39898b661a582732173985396719731a6218621762191402130321061a58573a2738273817395439143904382a14031a6212130321043a7957487a3a2732173a371 box27686_20_gram1370_run0_eq (box27686_20_gram1370_run32_eq)

def box27686_20_gram1370 : Tree 12 := .close 51 0x1032326163b996b8b39898b6617575a3a382763296716371826186217621321086b963b9b39898b661a582732173985396719731a6218621762191402130321061a58573a2738273817395439143904382a14031a6212130321043a7957487a3a2732173a371
private theorem box27686_20_gram1370_checked : box27686_20_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1368_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1370_run (by decide +kernel)

def box27686_20_gram1368 : Tree 12 := .split 5 0x5471537187a175a1a471 3 7 (35407152952787) box27686_20_gram1369 box27686_20_gram1370
private theorem box27686_20_gram1368_checked : box27686_20_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1366_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1368_run box27686_20_gram1368_left_eq box27686_20_gram1368_right_eq box27686_20_gram1369_checked box27686_20_gram1370_checked

def box27686_20_gram1366 : Tree 12 := .split 7 0x9731914040319143437170317621 1 10 (127298699148774) box27686_20_gram1367 box27686_20_gram1368
private theorem box27686_20_gram1366_checked : box27686_20_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1365_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1366_run box27686_20_gram1366_left_eq box27686_20_gram1366_right_eq box27686_20_gram1367_checked box27686_20_gram1368_checked

private def box27686_20_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1365_right.bind (run row27686Orientation.signs 28 0x7621602121303210b794a2732173b16264719731914021303210617575a391435371403176212130321043a775a32173a073a37153714371))).map Grid.toRows)
private def box27686_20_gram1371_run0 : Option (Grid 12) := box27686_20_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1371_run0_eq : (box27686_20_gram1365_right.bind (run row27686Orientation.signs 28 0x7621602121303210b794a2732173b16264719731914021303210617575a391435371403176212130321043a775a32173a073a37153714371)) = box27686_20_gram1371_run0 := by decide +kernel

private theorem box27686_20_gram1371_run : box27686_20_gram1365_right.bind (run row27686Orientation.signs 28 0x7621602121303210b794a2732173b16264719731914021303210617575a391435371403176212130321043a775a32173a073a37153714371) = box27686_20_gram1371_run0 :=
  box27686_20_gram1371_run0_eq

private def box27686_20_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1371_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1371_left : Option (Grid 12) := box27686_20_gram1371_leftRows.map Grid.ofRows
private theorem box27686_20_gram1371_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1371_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1371_left := by decide +kernel

private def box27686_20_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1371_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1371_right : Option (Grid 12) := box27686_20_gram1371_rightRows.map Grid.ofRows
private theorem box27686_20_gram1371_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1371_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1371_right := by decide +kernel

private def box27686_20_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1371_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b78398a2b78186716371826192a0a94063b8b39898b692a382a3b19382738173b38186719640b17664a561a5b175a97487a3b783a27387a175a154a1a471a371a621a021))).map Grid.toRows)
private def box27686_20_gram1372_run0 : Option (Grid 12) := box27686_20_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1372_run0_eq : (box27686_20_gram1371_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b78398a2b78186716371826192a0a94063b8b39898b692a382a3b19382738173b38186719640b17664a561a5b175a97487a3b783a27387a175a154a1a471a371a621a021)) = box27686_20_gram1372_run0 := by decide +kernel

private def box27686_20_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1372_run0.bind (run row27686Orientation.signs 6 0x63b996b898b6b376b78398a2))).map Grid.toRows)
private def box27686_20_gram1372_run32 : Option (Grid 12) := box27686_20_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1372_run32_eq : (box27686_20_gram1372_run0.bind (run row27686Orientation.signs 6 0x63b996b898b6b376b78398a2)) = box27686_20_gram1372_run32 := by decide +kernel

private theorem box27686_20_gram1372_run : box27686_20_gram1371_left.bind (run row27686Orientation.signs 38 0x63b996b898b6b376b78398a2b78186716371826192a0a94063b8b39898b692a382a3b19382738173b38186719640b17664a561a5b175a97487a3b783a27387a175a154a1a471a371a621a021) = box27686_20_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b898b6b376b78398a2b78186716371826192a0a94063b8b39898b692a382a3b19382738173b38186719640b17664a561a5b175a97487a3b783a27387a175a154a1a471a371a621a021 box27686_20_gram1372_run0_eq (box27686_20_gram1372_run32_eq)

def box27686_20_gram1372 : Tree 12 := .close 38 0x63b996b898b6b376b78398a2b78186716371826192a0a94063b8b39898b692a382a3b19382738173b38186719640b17664a561a5b175a97487a3b783a27387a175a154a1a471a371a621a021
private theorem box27686_20_gram1372_checked : box27686_20_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1371_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1372_run (by decide +kernel)

private def box27686_20_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1371_right.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b193b78382739143b381423143a7b1766475b175617587a375a3b78387a164a154a1a371a621))).map Grid.toRows)
private def box27686_20_gram1373_run0 : Option (Grid 12) := box27686_20_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1373_run0_eq : (box27686_20_gram1371_right.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b193b78382739143b381423143a7b1766475b175617587a375a3b78387a164a154a1a371a621)) = box27686_20_gram1373_run0 := by decide +kernel

private theorem box27686_20_gram1373_run : box27686_20_gram1371_right.bind (run row27686Orientation.signs 25 0x21b6b264b493b193b283b371b193b78382739143b381423143a7b1766475b175617587a375a3b78387a164a154a1a371a621) = box27686_20_gram1373_run0 :=
  box27686_20_gram1373_run0_eq

def box27686_20_gram1373 : Tree 12 := .close 25 0x21b6b264b493b193b283b371b193b78382739143b381423143a7b1766475b175617587a375a3b78387a164a154a1a371a621
private theorem box27686_20_gram1373_checked : box27686_20_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1371_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1373_run (by decide +kernel)

def box27686_20_gram1371 : Tree 12 := .split 28 0x7621602121303210b794a2732173b16264719731914021303210617575a391435371403176212130321043a775a32173a073a37153714371 1 10 (127298699148774) box27686_20_gram1372 box27686_20_gram1373
private theorem box27686_20_gram1371_checked : box27686_20_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1365_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1371_run box27686_20_gram1371_left_eq box27686_20_gram1371_right_eq box27686_20_gram1372_checked box27686_20_gram1373_checked

def box27686_20_gram1365 : Tree 12 := .split 7 0x2130321061a5a62143a7a2732173 1 7 (-35859546445317) box27686_20_gram1366 box27686_20_gram1371
private theorem box27686_20_gram1365_checked : box27686_20_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1357_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1365_run box27686_20_gram1365_left_eq box27686_20_gram1365_right_eq box27686_20_gram1366_checked box27686_20_gram1371_checked

def box27686_20_gram1357 : Tree 12 := .split 1 0xa471 3 7 (29467159600769) box27686_20_gram1358 box27686_20_gram1365
theorem box27686_20_gram1357_checked : box27686_20_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1356_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1357_run box27686_20_gram1357_left_eq box27686_20_gram1357_right_eq box27686_20_gram1358_checked box27686_20_gram1365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
