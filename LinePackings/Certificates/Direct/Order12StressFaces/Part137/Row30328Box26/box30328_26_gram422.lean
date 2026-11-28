module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram422_run : box30328_26_gram421_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram421_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram421_left

private def box30328_26_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_left 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram422_left : Option (Grid 12) := box30328_26_gram422_leftRows.map Grid.ofRows
private theorem box30328_26_gram422_left_eq : splitChild? row30328Orientation.signs box30328_26_gram421_left 0 0 5 7 (-147645824329605) false = box30328_26_gram422_left := by decide +kernel

private def box30328_26_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_left 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram422_right : Option (Grid 12) := box30328_26_gram422_rightRows.map Grid.ofRows
private theorem box30328_26_gram422_right_eq : splitChild? row30328Orientation.signs box30328_26_gram421_left 0 0 5 7 (-147645824329605) true = box30328_26_gram422_right := by decide +kernel

private def box30328_26_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram422_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_26_gram423_run0 : Option (Grid 12) := box30328_26_gram423_run0Rows.map Grid.ofRows
private theorem box30328_26_gram423_run0_eq : (box30328_26_gram422_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_26_gram423_run0 := by decide +kernel

private theorem box30328_26_gram423_run : box30328_26_gram422_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_26_gram423_run0 :=
  box30328_26_gram423_run0_eq

private def box30328_26_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram423_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram423_left : Option (Grid 12) := box30328_26_gram423_leftRows.map Grid.ofRows
private theorem box30328_26_gram423_left_eq : splitChild? row30328Orientation.signs box30328_26_gram423_run0 0 0 0 5 (197456956895869) false = box30328_26_gram423_left := by decide +kernel

private def box30328_26_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram423_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram423_right : Option (Grid 12) := box30328_26_gram423_rightRows.map Grid.ofRows
private theorem box30328_26_gram423_right_eq : splitChild? row30328Orientation.signs box30328_26_gram423_run0 0 0 0 5 (197456956895869) true = box30328_26_gram423_right := by decide +kernel

private def box30328_26_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram423_left.bind (run row30328Orientation.signs 32 0x61a991726172a6b076b0a1b071b097a072a0ba7092a690a2a672a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_26_gram424_run0 : Option (Grid 12) := box30328_26_gram424_run0Rows.map Grid.ofRows
private theorem box30328_26_gram424_run0_eq : (box30328_26_gram423_left.bind (run row30328Orientation.signs 32 0x61a991726172a6b076b0a1b071b097a072a0ba7092a690a2a672a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_26_gram424_run0 := by decide +kernel

private def box30328_26_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram424_run0.bind (run row30328Orientation.signs 11 0x61a991726172a6b076b0a1b071b097a072a0ba7092a6))).map Grid.toRows)
private def box30328_26_gram424_run32 : Option (Grid 12) := box30328_26_gram424_run32Rows.map Grid.ofRows
private theorem box30328_26_gram424_run32_eq : (box30328_26_gram424_run0.bind (run row30328Orientation.signs 11 0x61a991726172a6b076b0a1b071b097a072a0ba7092a6)) = box30328_26_gram424_run32 := by decide +kernel

private theorem box30328_26_gram424_run : box30328_26_gram423_left.bind (run row30328Orientation.signs 43 0x61a991726172a6b076b0a1b071b097a072a0ba7092a690a2a672a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_26_gram424_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a991726172a6b076b0a1b071b097a072a0ba7092a690a2a672a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_26_gram424_run0_eq (box30328_26_gram424_run32_eq)

def box30328_26_gram424 : Tree 12 := .close 43 0x61a991726172a6b076b0a1b071b097a072a0ba7092a690a2a672a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_26_gram424_checked : box30328_26_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram423_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram424_run (by decide +kernel)

private def box30328_26_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram423_right.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a097a692a6a2b5b1a5a672a172a072b052b271b071a051ba21a1b071b02170721072b571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_26_gram425_run0 : Option (Grid 12) := box30328_26_gram425_run0Rows.map Grid.ofRows
private theorem box30328_26_gram425_run0_eq : (box30328_26_gram423_right.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a097a692a6a2b5b1a5a672a172a072b052b271b071a051ba21a1b071b02170721072b571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150)) = box30328_26_gram425_run0 := by decide +kernel

private def box30328_26_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram425_run0.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a0))).map Grid.toRows)
private def box30328_26_gram425_run32 : Option (Grid 12) := box30328_26_gram425_run32Rows.map Grid.ofRows
private theorem box30328_26_gram425_run32_eq : (box30328_26_gram425_run0.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a0)) = box30328_26_gram425_run32 := by decide +kernel

private def box30328_26_gram425_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram425_run32.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_26_gram425_run64 : Option (Grid 12) := box30328_26_gram425_run64Rows.map Grid.ofRows
private theorem box30328_26_gram425_run64_eq : (box30328_26_gram425_run32.bind (run row30328Orientation.signs 32 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b0)) = box30328_26_gram425_run64 := by decide +kernel

private def box30328_26_gram425_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram425_run64.bind (run row30328Orientation.signs 24 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a1729172))).map Grid.toRows)
private def box30328_26_gram425_run96 : Option (Grid 12) := box30328_26_gram425_run96Rows.map Grid.ofRows
private theorem box30328_26_gram425_run96_eq : (box30328_26_gram425_run64.bind (run row30328Orientation.signs 24 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a1729172)) = box30328_26_gram425_run96 := by decide +kernel

private theorem box30328_26_gram425_run : box30328_26_gram423_right.bind (run row30328Orientation.signs 120 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a097a692a6a2b5b1a5a672a172a072b052b271b071a051ba21a1b071b02170721072b571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150) = box30328_26_gram425_run96 :=
  run_from_eq row30328Orientation.signs 32 88 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a097a692a6a2b5b1a5a672a172a072b052b271b071a051ba21a1b071b02170721072b571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150 box30328_26_gram425_run0_eq (run_from_eq row30328Orientation.signs 32 56 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a0 box30328_26_gram425_run32_eq (run_from_eq row30328Orientation.signs 32 24 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b0 box30328_26_gram425_run64_eq (box30328_26_gram425_run96_eq)))

def box30328_26_gram425 : Tree 12 := .close 120 0x6520651061a960a9a0969076a172a0726072907160719761762171b097a072a0a670a61061a9217690a2a672a17291726172a07260729062b05276b1b2719271a05171b097a072a0a67061a992a6a2b5b1a590a2a672a17291726172a0726072b052b2719271b071a051ba21a1b071b072a0a67092a6a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b061b072a0a670a2b5b1a5a1729172a0726072b052b271b071a051ba21a1b071b072a097a692a6a2b5b1a5a672a172a072b052b271b071a051ba21a1b071b02170721072b571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150
private theorem box30328_26_gram425_checked : box30328_26_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram423_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram425_run (by decide +kernel)

def box30328_26_gram423 : Tree 12 := .split 1 0xba75 0 5 (197456956895869) box30328_26_gram424 box30328_26_gram425
private theorem box30328_26_gram423_checked : box30328_26_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram422_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram423_run box30328_26_gram423_left_eq box30328_26_gram423_right_eq box30328_26_gram424_checked box30328_26_gram425_checked

private def box30328_26_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram422_right.bind (run row30328Orientation.signs 6 0x72b5b2a672a6a6b771a5ba75))).map Grid.toRows)
private def box30328_26_gram426_run0 : Option (Grid 12) := box30328_26_gram426_run0Rows.map Grid.ofRows
private theorem box30328_26_gram426_run0_eq : (box30328_26_gram422_right.bind (run row30328Orientation.signs 6 0x72b5b2a672a6a6b771a5ba75)) = box30328_26_gram426_run0 := by decide +kernel

private theorem box30328_26_gram426_run : box30328_26_gram422_right.bind (run row30328Orientation.signs 6 0x72b5b2a672a6a6b771a5ba75) = box30328_26_gram426_run0 :=
  box30328_26_gram426_run0_eq

private def box30328_26_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram426_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram426_left : Option (Grid 12) := box30328_26_gram426_leftRows.map Grid.ofRows
private theorem box30328_26_gram426_left_eq : splitChild? row30328Orientation.signs box30328_26_gram426_run0 0 0 0 5 (197456956895869) false = box30328_26_gram426_left := by decide +kernel

private def box30328_26_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram426_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram426_right : Option (Grid 12) := box30328_26_gram426_rightRows.map Grid.ofRows
private theorem box30328_26_gram426_right_eq : splitChild? row30328Orientation.signs box30328_26_gram426_run0 0 0 0 5 (197456956895869) true = box30328_26_gram426_right := by decide +kernel

private def box30328_26_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram426_left.bind (run row30328Orientation.signs 15 0x10b7b1a571a5b0a5a175b075a1527152b052b25150212170725021507120))).map Grid.toRows)
private def box30328_26_gram427_run0 : Option (Grid 12) := box30328_26_gram427_run0Rows.map Grid.ofRows
private theorem box30328_26_gram427_run0_eq : (box30328_26_gram426_left.bind (run row30328Orientation.signs 15 0x10b7b1a571a5b0a5a175b075a1527152b052b25150212170725021507120)) = box30328_26_gram427_run0 := by decide +kernel

private theorem box30328_26_gram427_run : box30328_26_gram426_left.bind (run row30328Orientation.signs 15 0x10b7b1a571a5b0a5a175b075a1527152b052b25150212170725021507120) = box30328_26_gram427_run0 :=
  box30328_26_gram427_run0_eq

def box30328_26_gram427 : Tree 12 := .close 15 0x10b7b1a571a5b0a5a175b075a1527152b052b25150212170725021507120
private theorem box30328_26_gram427_checked : box30328_26_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram426_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram427_run (by decide +kernel)

private def box30328_26_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram426_right.bind (run row30328Orientation.signs 32 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6b1a597a2a672a1729172a0726072a05171b02170721097a692a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b25121507120))).map Grid.toRows)
private def box30328_26_gram428_run0 : Option (Grid 12) := box30328_26_gram428_run0Rows.map Grid.ofRows
private theorem box30328_26_gram428_run0_eq : (box30328_26_gram426_right.bind (run row30328Orientation.signs 32 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6b1a597a2a672a1729172a0726072a05171b02170721097a692a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b25121507120)) = box30328_26_gram428_run0 := by decide +kernel

private def box30328_26_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram428_run0.bind (run row30328Orientation.signs 30 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6))).map Grid.toRows)
private def box30328_26_gram428_run32 : Option (Grid 12) := box30328_26_gram428_run32Rows.map Grid.ofRows
private theorem box30328_26_gram428_run32_eq : (box30328_26_gram428_run0.bind (run row30328Orientation.signs 30 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6)) = box30328_26_gram428_run32 := by decide +kernel

private theorem box30328_26_gram428_run : box30328_26_gram426_right.bind (run row30328Orientation.signs 62 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6b1a597a2a672a1729172a0726072a05171b02170721097a692a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b25121507120) = box30328_26_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6b1a597a2a672a1729172a0726072a05171b02170721097a692a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b25121507120 box30328_26_gram428_run0_eq (box30328_26_gram428_run32_eq)

def box30328_26_gram428 : Tree 12 := .close 62 0xa096a072607276b190719761705171b097a072a0a67061a990a270a2a17291726172a07260729062b052b2719271b071a05161b072a0a670a15092a6b1a597a2a672a1729172a0726072a05171b02170721097a692a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b25121507120
private theorem box30328_26_gram428_checked : box30328_26_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram428_run (by decide +kernel)

def box30328_26_gram426 : Tree 12 := .split 6 0x72b5b2a672a6a6b771a5ba75 0 5 (197456956895869) box30328_26_gram427 box30328_26_gram428
private theorem box30328_26_gram426_checked : box30328_26_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram422_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram426_run box30328_26_gram426_left_eq box30328_26_gram426_right_eq box30328_26_gram427_checked box30328_26_gram428_checked

def box30328_26_gram422 : Tree 12 := .split 0 0x0 5 7 (-147645824329605) box30328_26_gram423 box30328_26_gram426
theorem box30328_26_gram422_checked : box30328_26_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram422_run box30328_26_gram422_left_eq box30328_26_gram422_right_eq box30328_26_gram423_checked box30328_26_gram426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
