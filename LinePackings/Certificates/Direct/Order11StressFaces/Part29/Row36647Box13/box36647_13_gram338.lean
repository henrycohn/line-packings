module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram322_right.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265))).map Grid.toRows)
private def box36647_13_gram338_run0 : Option (Grid 11) := box36647_13_gram338_run0Rows.map Grid.ofRows
private theorem box36647_13_gram338_run0_eq : (box36647_13_gram322_right.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265)) = box36647_13_gram338_run0 := by decide +kernel

private theorem box36647_13_gram338_run : box36647_13_gram322_right.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265) = box36647_13_gram338_run0 :=
  box36647_13_gram338_run0_eq

private def box36647_13_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram338_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram338_left : Option (Grid 11) := box36647_13_gram338_leftRows.map Grid.ofRows
private theorem box36647_13_gram338_left_eq : splitChild? row36647Orientation.signs box36647_13_gram338_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram338_left := by decide +kernel

private def box36647_13_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram338_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram338_right : Option (Grid 11) := box36647_13_gram338_rightRows.map Grid.ofRows
private theorem box36647_13_gram338_right_eq : splitChild? row36647Orientation.signs box36647_13_gram338_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram338_right := by decide +kernel

private def box36647_13_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram338_left.bind (run row36647Orientation.signs 6 0x216561949864915486949564))).map Grid.toRows)
private def box36647_13_gram339_run0 : Option (Grid 11) := box36647_13_gram339_run0Rows.map Grid.ofRows
private theorem box36647_13_gram339_run0_eq : (box36647_13_gram338_left.bind (run row36647Orientation.signs 6 0x216561949864915486949564)) = box36647_13_gram339_run0 := by decide +kernel

private theorem box36647_13_gram339_run : box36647_13_gram338_left.bind (run row36647Orientation.signs 6 0x216561949864915486949564) = box36647_13_gram339_run0 :=
  box36647_13_gram339_run0_eq

private def box36647_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram339_run0 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram339_left : Option (Grid 11) := box36647_13_gram339_leftRows.map Grid.ofRows
private theorem box36647_13_gram339_left_eq : splitChild? row36647Orientation.signs box36647_13_gram339_run0 0 0 5 6 (138346814106349) false = box36647_13_gram339_left := by decide +kernel

private def box36647_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram339_run0 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram339_right : Option (Grid 11) := box36647_13_gram339_rightRows.map Grid.ofRows
private theorem box36647_13_gram339_right_eq : splitChild? row36647Orientation.signs box36647_13_gram339_run0 0 0 5 6 (138346814106349) true = box36647_13_gram339_right := by decide +kernel

private def box36647_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram339_left.bind (run row36647Orientation.signs 8 0x806585a686a460525061a465a265819491646152))).map Grid.toRows)
private def box36647_13_gram340_run0 : Option (Grid 11) := box36647_13_gram340_run0Rows.map Grid.ofRows
private theorem box36647_13_gram340_run0_eq : (box36647_13_gram339_left.bind (run row36647Orientation.signs 8 0x806585a686a460525061a465a265819491646152)) = box36647_13_gram340_run0 := by decide +kernel

private def box36647_13_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram340_run0.bind (run row36647Orientation.signs 2 0x806585a6))).map Grid.toRows)
private def box36647_13_gram340_run8 : Option (Grid 11) := box36647_13_gram340_run8Rows.map Grid.ofRows
private theorem box36647_13_gram340_run8_eq : (box36647_13_gram340_run0.bind (run row36647Orientation.signs 2 0x806585a6)) = box36647_13_gram340_run8 := by decide +kernel

private theorem box36647_13_gram340_run : box36647_13_gram339_left.bind (run row36647Orientation.signs 10 0x806585a686a460525061a465a265819491646152) = box36647_13_gram340_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x806585a686a460525061a465a265819491646152 box36647_13_gram340_run0_eq (box36647_13_gram340_run8_eq)

private def box36647_13_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram340_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram340_left : Option (Grid 11) := box36647_13_gram340_leftRows.map Grid.ofRows
private theorem box36647_13_gram340_left_eq : splitChild? row36647Orientation.signs box36647_13_gram340_run8 0 0 4 5 (14568752610477) false = box36647_13_gram340_left := by decide +kernel

private def box36647_13_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram340_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram340_right : Option (Grid 11) := box36647_13_gram340_rightRows.map Grid.ofRows
private theorem box36647_13_gram340_right_eq : splitChild? row36647Orientation.signs box36647_13_gram340_run8 0 0 4 5 (14568752610477) true = box36647_13_gram340_right := by decide +kernel

private def box36647_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram340_left.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a67495a465426595648564865460525041))).map Grid.toRows)
private def box36647_13_gram341_run0 : Option (Grid 11) := box36647_13_gram341_run0Rows.map Grid.ofRows
private theorem box36647_13_gram341_run0_eq : (box36647_13_gram340_left.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a67495a465426595648564865460525041)) = box36647_13_gram341_run0 := by decide +kernel

private def box36647_13_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram341_run0.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a6))).map Grid.toRows)
private def box36647_13_gram341_run8 : Option (Grid 11) := box36647_13_gram341_run8Rows.map Grid.ofRows
private theorem box36647_13_gram341_run8_eq : (box36647_13_gram341_run0.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a6)) = box36647_13_gram341_run8 := by decide +kernel

private def box36647_13_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram341_run8.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a6))).map Grid.toRows)
private def box36647_13_gram341_run16 : Option (Grid 11) := box36647_13_gram341_run16Rows.map Grid.ofRows
private theorem box36647_13_gram341_run16_eq : (box36647_13_gram341_run8.bind (run row36647Orientation.signs 8 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a6)) = box36647_13_gram341_run16 := by decide +kernel

private def box36647_13_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram341_run16.bind (run row36647Orientation.signs 8 0xa982823032744385539785a69382821080658164))).map Grid.toRows)
private def box36647_13_gram341_run24 : Option (Grid 11) := box36647_13_gram341_run24Rows.map Grid.ofRows
private theorem box36647_13_gram341_run24_eq : (box36647_13_gram341_run16.bind (run row36647Orientation.signs 8 0xa982823032744385539785a69382821080658164)) = box36647_13_gram341_run24 := by decide +kernel

private def box36647_13_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram341_run24.bind (run row36647Orientation.signs 2 0xa9828230))).map Grid.toRows)
private def box36647_13_gram341_run32 : Option (Grid 11) := box36647_13_gram341_run32Rows.map Grid.ofRows
private theorem box36647_13_gram341_run32_eq : (box36647_13_gram341_run24.bind (run row36647Orientation.signs 2 0xa9828230)) = box36647_13_gram341_run32 := by decide +kernel

private theorem box36647_13_gram341_run : box36647_13_gram340_left.bind (run row36647Orientation.signs 34 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a67495a465426595648564865460525041) = box36647_13_gram341_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a67495a465426595648564865460525041 box36647_13_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a6 box36647_13_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a6 box36647_13_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa982823032744385539785a69382821080658164 box36647_13_gram341_run24_eq (box36647_13_gram341_run32_eq))))

def box36647_13_gram341 : Tree 11 := .close 34 0xa982823032744385539785a693828210806581649854865485a682a6865485a6865485a692a68194a964865492549154506185a67495a465426595648564865460525041
private theorem box36647_13_gram341_checked : box36647_13_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram340_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram341_run (by decide +kernel)

private def box36647_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram340_right.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a180615061502181a64265a165216561544251))).map Grid.toRows)
private def box36647_13_gram342_run0 : Option (Grid 11) := box36647_13_gram342_run0Rows.map Grid.ofRows
private theorem box36647_13_gram342_run0_eq : (box36647_13_gram340_right.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a180615061502181a64265a165216561544251)) = box36647_13_gram342_run0 := by decide +kernel

private def box36647_13_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram342_run0.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a18061))).map Grid.toRows)
private def box36647_13_gram342_run8 : Option (Grid 11) := box36647_13_gram342_run8Rows.map Grid.ofRows
private theorem box36647_13_gram342_run8_eq : (box36647_13_gram342_run0.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a18061)) = box36647_13_gram342_run8 := by decide +kernel

private def box36647_13_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram342_run8.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a4826052))).map Grid.toRows)
private def box36647_13_gram342_run16 : Option (Grid 11) := box36647_13_gram342_run16Rows.map Grid.ofRows
private theorem box36647_13_gram342_run16_eq : (box36647_13_gram342_run8.bind (run row36647Orientation.signs 8 0x8160812082a686a5806586a48154a4826052)) = box36647_13_gram342_run16 := by decide +kernel

private def box36647_13_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram342_run16.bind (run row36647Orientation.signs 1 0x8160))).map Grid.toRows)
private def box36647_13_gram342_run24 : Option (Grid 11) := box36647_13_gram342_run24Rows.map Grid.ofRows
private theorem box36647_13_gram342_run24_eq : (box36647_13_gram342_run16.bind (run row36647Orientation.signs 1 0x8160)) = box36647_13_gram342_run24 := by decide +kernel

private theorem box36647_13_gram342_run : box36647_13_gram340_right.bind (run row36647Orientation.signs 25 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a180615061502181a64265a165216561544251) = box36647_13_gram342_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a180615061502181a64265a165216561544251 box36647_13_gram342_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a18061 box36647_13_gram342_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x8160812082a686a5806586a48154a4826052 box36647_13_gram342_run16_eq (box36647_13_gram342_run24_eq)))

def box36647_13_gram342 : Tree 11 := .close 25 0x8160812082a686a5806586a48154a482605285425061821085a682a6605286a180615061502181a64265a165216561544251
private theorem box36647_13_gram342_checked : box36647_13_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram340_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram342_run (by decide +kernel)

def box36647_13_gram340 : Tree 11 := .split 10 0x806585a686a460525061a465a265819491646152 4 5 (14568752610477) box36647_13_gram341 box36647_13_gram342
private theorem box36647_13_gram340_checked : box36647_13_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram339_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram340_run box36647_13_gram340_left_eq box36647_13_gram340_right_eq box36647_13_gram341_checked box36647_13_gram342_checked

private def box36647_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram339_right.bind (run row36647Orientation.signs 8 0x60525061615285a682a6a265216595649164a062506261526052))).map Grid.toRows)
private def box36647_13_gram343_run0 : Option (Grid 11) := box36647_13_gram343_run0Rows.map Grid.ofRows
private theorem box36647_13_gram343_run0_eq : (box36647_13_gram339_right.bind (run row36647Orientation.signs 8 0x60525061615285a682a6a265216595649164a062506261526052)) = box36647_13_gram343_run0 := by decide +kernel

private def box36647_13_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram343_run0.bind (run row36647Orientation.signs 5 0x60525061615285a682a6))).map Grid.toRows)
private def box36647_13_gram343_run8 : Option (Grid 11) := box36647_13_gram343_run8Rows.map Grid.ofRows
private theorem box36647_13_gram343_run8_eq : (box36647_13_gram343_run0.bind (run row36647Orientation.signs 5 0x60525061615285a682a6)) = box36647_13_gram343_run8 := by decide +kernel

private theorem box36647_13_gram343_run : box36647_13_gram339_right.bind (run row36647Orientation.signs 13 0x60525061615285a682a6a265216595649164a062506261526052) = box36647_13_gram343_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x60525061615285a682a6a265216595649164a062506261526052 box36647_13_gram343_run0_eq (box36647_13_gram343_run8_eq)

private def box36647_13_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram343_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram343_left : Option (Grid 11) := box36647_13_gram343_leftRows.map Grid.ofRows
private theorem box36647_13_gram343_left_eq : splitChild? row36647Orientation.signs box36647_13_gram343_run8 0 0 4 5 (14568752610477) false = box36647_13_gram343_left := by decide +kernel

private def box36647_13_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram343_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram343_right : Option (Grid 11) := box36647_13_gram343_rightRows.map Grid.ofRows
private theorem box36647_13_gram343_right_eq : splitChild? row36647Orientation.signs box36647_13_gram343_run8 0 0 4 5 (14568752610477) true = box36647_13_gram343_right := by decide +kernel

private def box36647_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram343_left.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a9647654925491547495a46542659564856460525041))).map Grid.toRows)
private def box36647_13_gram344_run0 : Option (Grid 11) := box36647_13_gram344_run0Rows.map Grid.ofRows
private theorem box36647_13_gram344_run0_eq : (box36647_13_gram343_left.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a9647654925491547495a46542659564856460525041)) = box36647_13_gram344_run0 := by decide +kernel

private def box36647_13_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_run0.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a96476549254))).map Grid.toRows)
private def box36647_13_gram344_run8 : Option (Grid 11) := box36647_13_gram344_run8Rows.map Grid.ofRows
private theorem box36647_13_gram344_run8_eq : (box36647_13_gram344_run0.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a96476549254)) = box36647_13_gram344_run8 := by decide +kernel

private def box36647_13_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_run8.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a6806586548154))).map Grid.toRows)
private def box36647_13_gram344_run16 : Option (Grid 11) := box36647_13_gram344_run16Rows.map Grid.ofRows
private theorem box36647_13_gram344_run16_eq : (box36647_13_gram344_run8.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a6806586548154)) = box36647_13_gram344_run16 := by decide +kernel

private def box36647_13_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_run16.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a6))).map Grid.toRows)
private def box36647_13_gram344_run24 : Option (Grid 11) := box36647_13_gram344_run24Rows.map Grid.ofRows
private theorem box36647_13_gram344_run24_eq : (box36647_13_gram344_run16.bind (run row36647Orientation.signs 8 0x82a985a680659854865481547083876085a68654708385a68065865485a6)) = box36647_13_gram344_run24 := by decide +kernel

private def box36647_13_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_run24.bind (run row36647Orientation.signs 7 0x82a985a680659854865481547083))).map Grid.toRows)
private def box36647_13_gram344_run32 : Option (Grid 11) := box36647_13_gram344_run32Rows.map Grid.ofRows
private theorem box36647_13_gram344_run32_eq : (box36647_13_gram344_run24.bind (run row36647Orientation.signs 7 0x82a985a680659854865481547083)) = box36647_13_gram344_run32 := by decide +kernel

private theorem box36647_13_gram344_run : box36647_13_gram343_left.bind (run row36647Orientation.signs 39 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a9647654925491547495a46542659564856460525041) = box36647_13_gram344_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a9647654925491547495a46542659564856460525041 box36647_13_gram344_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a96476549254 box36647_13_gram344_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a6806586548154 box36647_13_gram344_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x82a985a680659854865481547083876085a68654708385a68065865485a6 box36647_13_gram344_run24_eq (box36647_13_gram344_run32_eq))))

private def box36647_13_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram344_run32 0 0 5 6 (144535717181143) false).map Grid.toRows)
private def box36647_13_gram344_left : Option (Grid 11) := box36647_13_gram344_leftRows.map Grid.ofRows
private theorem box36647_13_gram344_left_eq : splitChild? row36647Orientation.signs box36647_13_gram344_run32 0 0 5 6 (144535717181143) false = box36647_13_gram344_left := by decide +kernel

private def box36647_13_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram344_run32 0 0 5 6 (144535717181143) true).map Grid.toRows)
private def box36647_13_gram344_right : Option (Grid 11) := box36647_13_gram344_rightRows.map Grid.ofRows
private theorem box36647_13_gram344_right_eq : splitChild? row36647Orientation.signs box36647_13_gram344_run32 0 0 5 6 (144535717181143) true = box36647_13_gram344_right := by decide +kernel

private def box36647_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_left.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a2654265806595648564865481549382506132708210))).map Grid.toRows)
private def box36647_13_gram345_run0 : Option (Grid 11) := box36647_13_gram345_run0Rows.map Grid.ofRows
private theorem box36647_13_gram345_run0_eq : (box36647_13_gram344_left.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a2654265806595648564865481549382506132708210)) = box36647_13_gram345_run0 := by decide +kernel

private def box36647_13_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram345_run0.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a26542658065))).map Grid.toRows)
private def box36647_13_gram345_run8 : Option (Grid 11) := box36647_13_gram345_run8Rows.map Grid.ofRows
private theorem box36647_13_gram345_run8_eq : (box36647_13_gram345_run0.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a26542658065)) = box36647_13_gram345_run8 := by decide +kernel

private def box36647_13_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram345_run8.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210))).map Grid.toRows)
private def box36647_13_gram345_run16 : Option (Grid 11) := box36647_13_gram345_run16Rows.map Grid.ofRows
private theorem box36647_13_gram345_run16_eq : (box36647_13_gram345_run8.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210)) = box36647_13_gram345_run16 := by decide +kernel

private def box36647_13_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram345_run16.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a9649854))).map Grid.toRows)
private def box36647_13_gram345_run24 : Option (Grid 11) := box36647_13_gram345_run24Rows.map Grid.ofRows
private theorem box36647_13_gram345_run24_eq : (box36647_13_gram345_run16.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a9649854)) = box36647_13_gram345_run24 := by decide +kernel

private def box36647_13_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram345_run24.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385))).map Grid.toRows)
private def box36647_13_gram345_run32 : Option (Grid 11) := box36647_13_gram345_run32Rows.map Grid.ofRows
private theorem box36647_13_gram345_run32_eq : (box36647_13_gram345_run24.bind (run row36647Orientation.signs 8 0x42854275728382738753534232708720821082a9539785a692a69385)) = box36647_13_gram345_run32 := by decide +kernel

private def box36647_13_gram345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram345_run32.bind (run row36647Orientation.signs 6 0x428542757283827387535342))).map Grid.toRows)
private def box36647_13_gram345_run40 : Option (Grid 11) := box36647_13_gram345_run40Rows.map Grid.ofRows
private theorem box36647_13_gram345_run40_eq : (box36647_13_gram345_run32.bind (run row36647Orientation.signs 6 0x428542757283827387535342)) = box36647_13_gram345_run40 := by decide +kernel

private theorem box36647_13_gram345_run : box36647_13_gram344_left.bind (run row36647Orientation.signs 46 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a2654265806595648564865481549382506132708210) = box36647_13_gram345_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a2654265806595648564865481549382506132708210 box36647_13_gram345_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a26542658065 box36647_13_gram345_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210 box36647_13_gram345_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a9649854 box36647_13_gram345_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x42854275728382738753534232708720821082a9539785a692a69385 box36647_13_gram345_run32_eq (box36647_13_gram345_run40_eq)))))

def box36647_13_gram345 : Tree 11 := .close 46 0x42854275728382738753534232708720821082a9539785a692a69385438580658194a98453743274a964985486547254915481547083438287428210539785a682a67495a465a2654265806595648564865481549382506132708210
private theorem box36647_13_gram345_checked : box36647_13_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram344_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram345_run (by decide +kernel)

private def box36647_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram344_right.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a265426580659564765470835062605232708760))).map Grid.toRows)
private def box36647_13_gram346_run0 : Option (Grid 11) := box36647_13_gram346_run0Rows.map Grid.ofRows
private theorem box36647_13_gram346_run0_eq : (box36647_13_gram344_right.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a265426580659564765470835062605232708760)) = box36647_13_gram346_run0 := by decide +kernel

private def box36647_13_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram346_run0.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a2654265))).map Grid.toRows)
private def box36647_13_gram346_run8 : Option (Grid 11) := box36647_13_gram346_run8Rows.map Grid.ofRows
private theorem box36647_13_gram346_run8_eq : (box36647_13_gram346_run0.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a2654265)) = box36647_13_gram346_run8 := by decide +kernel

private def box36647_13_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram346_run8.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a96498548654925481547083438260528542))).map Grid.toRows)
private def box36647_13_gram346_run16 : Option (Grid 11) := box36647_13_gram346_run16Rows.map Grid.ofRows
private theorem box36647_13_gram346_run16_eq : (box36647_13_gram346_run8.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a96498548654925481547083438260528542)) = box36647_13_gram346_run16 := by decide +kernel

private def box36647_13_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram346_run16.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964))).map Grid.toRows)
private def box36647_13_gram346_run24 : Option (Grid 11) := box36647_13_gram346_run24Rows.map Grid.ofRows
private theorem box36647_13_gram346_run24_eq : (box36647_13_gram346_run16.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a692a68065a984a964)) = box36647_13_gram346_run24 := by decide +kernel

private def box36647_13_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram346_run24.bind (run row36647Orientation.signs 5 0xa2858573827353423270))).map Grid.toRows)
private def box36647_13_gram346_run32 : Option (Grid 11) := box36647_13_gram346_run32Rows.map Grid.ofRows
private theorem box36647_13_gram346_run32_eq : (box36647_13_gram346_run24.bind (run row36647Orientation.signs 5 0xa2858573827353423270)) = box36647_13_gram346_run32 := by decide +kernel

private theorem box36647_13_gram346_run : box36647_13_gram344_right.bind (run row36647Orientation.signs 37 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a265426580659564765470835062605232708760) = box36647_13_gram346_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a265426580659564765470835062605232708760 box36647_13_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a2654265 box36647_13_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa28585738273534232708720821082a985a692a68065a984a96498548654925481547083438260528542 box36647_13_gram346_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa28585738273534232708720821082a985a692a68065a984a964 box36647_13_gram346_run24_eq (box36647_13_gram346_run32_eq))))

def box36647_13_gram346 : Tree 11 := .close 37 0xa28585738273534232708720821082a985a692a68065a984a964985486549254815470834382605285428760821082a985a692a6a465a265426580659564765470835062605232708760
private theorem box36647_13_gram346_checked : box36647_13_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram344_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram346_run (by decide +kernel)

def box36647_13_gram344 : Tree 11 := .split 39 0x82a985a680659854865481547083876085a68654708385a68065865485a686548742821082a985a680658654815485a692a686a48194a984a9647654925491547495a46542659564856460525041 5 6 (144535717181143) box36647_13_gram345 box36647_13_gram346
private theorem box36647_13_gram344_checked : box36647_13_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram344_run box36647_13_gram344_left_eq box36647_13_gram344_right_eq box36647_13_gram345_checked box36647_13_gram346_checked

private def box36647_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram343_right.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a9649164925461542154615260525061a46542652165619491544251))).map Grid.toRows)
private def box36647_13_gram347_run0 : Option (Grid 11) := box36647_13_gram347_run0Rows.map Grid.ofRows
private theorem box36647_13_gram347_run0_eq : (box36647_13_gram343_right.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a9649164925461542154615260525061a46542652165619491544251)) = box36647_13_gram347_run0 := by decide +kernel

private def box36647_13_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run0.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a96491649254615421546152))).map Grid.toRows)
private def box36647_13_gram347_run8 : Option (Grid 11) := box36647_13_gram347_run8Rows.map Grid.ofRows
private theorem box36647_13_gram347_run8_eq : (box36647_13_gram347_run0.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a96491649254615421546152)) = box36647_13_gram347_run8 := by decide +kernel

private def box36647_13_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run8.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a1658065))).map Grid.toRows)
private def box36647_13_gram347_run16 : Option (Grid 11) := box36647_13_gram347_run16Rows.map Grid.ofRows
private theorem box36647_13_gram347_run16_eq : (box36647_13_gram347_run8.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a1658065)) = box36647_13_gram347_run16 := by decide +kernel

private def box36647_13_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run16.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061))).map Grid.toRows)
private def box36647_13_gram347_run24 : Option (Grid 11) := box36647_13_gram347_run24Rows.map Grid.ofRows
private theorem box36647_13_gram347_run24_eq : (box36647_13_gram347_run16.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061)) = box36647_13_gram347_run24 := by decide +kernel

private def box36647_13_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run24.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a06150618210))).map Grid.toRows)
private def box36647_13_gram347_run32 : Option (Grid 11) := box36647_13_gram347_run32Rows.map Grid.ofRows
private theorem box36647_13_gram347_run32_eq : (box36647_13_gram347_run24.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a06150618210)) = box36647_13_gram347_run32 := by decide +kernel

private def box36647_13_gram347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run32.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a6))).map Grid.toRows)
private def box36647_13_gram347_run40 : Option (Grid 11) := box36647_13_gram347_run40Rows.map Grid.ofRows
private theorem box36647_13_gram347_run40_eq : (box36647_13_gram347_run32.bind (run row36647Orientation.signs 8 0x509885a6908686a585429041804150418610821040a885a681a6)) = box36647_13_gram347_run40 := by decide +kernel

private def box36647_13_gram347_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram347_run40.bind (run row36647Orientation.signs 5 0x509885a6908686a58542))).map Grid.toRows)
private def box36647_13_gram347_run48 : Option (Grid 11) := box36647_13_gram347_run48Rows.map Grid.ofRows
private theorem box36647_13_gram347_run48_eq : (box36647_13_gram347_run40.bind (run row36647Orientation.signs 5 0x509885a6908686a58542)) = box36647_13_gram347_run48 := by decide +kernel

private theorem box36647_13_gram347_run : box36647_13_gram343_right.bind (run row36647Orientation.signs 53 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a9649164925461542154615260525061a46542652165619491544251) = box36647_13_gram347_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a9649164925461542154615260525061a46542652165619491544251 box36647_13_gram347_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a96491649254615421546152 box36647_13_gram347_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a1658065 box36647_13_gram347_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061 box36647_13_gram347_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a06150618210 box36647_13_gram347_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x509885a6908686a585429041804150418610821040a885a681a6 box36647_13_gram347_run40_eq (box36647_13_gram347_run48_eq))))))

def box36647_13_gram347 : Tree 11 := .close 53 0x509885a6908686a585429041804150418610821040a885a681a686a58154805460528542a0615061821082a940a881949164985461526052a061806150614051502185a681a6a165806586a48194a9649164925461542154615260525061a46542652165619491544251
private theorem box36647_13_gram347_checked : box36647_13_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram343_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram347_run (by decide +kernel)

def box36647_13_gram343 : Tree 11 := .split 13 0x60525061615285a682a6a265216595649164a062506261526052 4 5 (14568752610477) box36647_13_gram344 box36647_13_gram347
private theorem box36647_13_gram343_checked : box36647_13_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram339_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram343_run box36647_13_gram343_left_eq box36647_13_gram343_right_eq box36647_13_gram344_checked box36647_13_gram347_checked

def box36647_13_gram339 : Tree 11 := .split 6 0x216561949864915486949564 5 6 (138346814106349) box36647_13_gram340 box36647_13_gram343
private theorem box36647_13_gram339_checked : box36647_13_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram338_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram339_run box36647_13_gram339_left_eq box36647_13_gram339_right_eq box36647_13_gram340_checked box36647_13_gram343_checked

private def box36647_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram338_right.bind (run row36647Orientation.signs 7 0xa062605250612165619498649164))).map Grid.toRows)
private def box36647_13_gram348_run0 : Option (Grid 11) := box36647_13_gram348_run0Rows.map Grid.ofRows
private theorem box36647_13_gram348_run0_eq : (box36647_13_gram338_right.bind (run row36647Orientation.signs 7 0xa062605250612165619498649164)) = box36647_13_gram348_run0 := by decide +kernel

private theorem box36647_13_gram348_run : box36647_13_gram338_right.bind (run row36647Orientation.signs 7 0xa062605250612165619498649164) = box36647_13_gram348_run0 :=
  box36647_13_gram348_run0_eq

private def box36647_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram348_run0 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram348_left : Option (Grid 11) := box36647_13_gram348_leftRows.map Grid.ofRows
private theorem box36647_13_gram348_left_eq : splitChild? row36647Orientation.signs box36647_13_gram348_run0 0 0 5 6 (138346814106349) false = box36647_13_gram348_left := by decide +kernel

private def box36647_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram348_run0 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram348_right : Option (Grid 11) := box36647_13_gram348_rightRows.map Grid.ofRows
private theorem box36647_13_gram348_right_eq : splitChild? row36647Orientation.signs box36647_13_gram348_run0 0 0 5 6 (138346814106349) true = box36647_13_gram348_right := by decide +kernel

private def box36647_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram348_left.bind (run row36647Orientation.signs 8 0x806182a686a460525061a465a2654265a165216581949164615260525061))).map Grid.toRows)
private def box36647_13_gram349_run0 : Option (Grid 11) := box36647_13_gram349_run0Rows.map Grid.ofRows
private theorem box36647_13_gram349_run0_eq : (box36647_13_gram348_left.bind (run row36647Orientation.signs 8 0x806182a686a460525061a465a2654265a165216581949164615260525061)) = box36647_13_gram349_run0 := by decide +kernel

private def box36647_13_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram349_run0.bind (run row36647Orientation.signs 7 0x806182a686a460525061a465a265))).map Grid.toRows)
private def box36647_13_gram349_run8 : Option (Grid 11) := box36647_13_gram349_run8Rows.map Grid.ofRows
private theorem box36647_13_gram349_run8_eq : (box36647_13_gram349_run0.bind (run row36647Orientation.signs 7 0x806182a686a460525061a465a265)) = box36647_13_gram349_run8 := by decide +kernel

private theorem box36647_13_gram349_run : box36647_13_gram348_left.bind (run row36647Orientation.signs 15 0x806182a686a460525061a465a2654265a165216581949164615260525061) = box36647_13_gram349_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x806182a686a460525061a465a2654265a165216581949164615260525061 box36647_13_gram349_run0_eq (box36647_13_gram349_run8_eq)

private def box36647_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram349_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram349_left : Option (Grid 11) := box36647_13_gram349_leftRows.map Grid.ofRows
private theorem box36647_13_gram349_left_eq : splitChild? row36647Orientation.signs box36647_13_gram349_run8 0 0 4 5 (14568752610477) false = box36647_13_gram349_left := by decide +kernel

private def box36647_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram349_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram349_right : Option (Grid 11) := box36647_13_gram349_rightRows.map Grid.ofRows
private theorem box36647_13_gram349_right_eq : splitChild? row36647Orientation.signs box36647_13_gram349_run8 0 0 4 5 (14568752610477) true = box36647_13_gram349_right := by decide +kernel

private def box36647_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram349_left.bind (run row36647Orientation.signs 8 0x402121a0a120a098a06598648061904186a4a084a96450614061a46542656052405240515041))).map Grid.toRows)
private def box36647_13_gram350_run0 : Option (Grid 11) := box36647_13_gram350_run0Rows.map Grid.ofRows
private theorem box36647_13_gram350_run0_eq : (box36647_13_gram349_left.bind (run row36647Orientation.signs 8 0x402121a0a120a098a06598648061904186a4a084a96450614061a46542656052405240515041)) = box36647_13_gram350_run0 := by decide +kernel

private def box36647_13_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram350_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a098a06598648061904186a4a084a964))).map Grid.toRows)
private def box36647_13_gram350_run8 : Option (Grid 11) := box36647_13_gram350_run8Rows.map Grid.ofRows
private theorem box36647_13_gram350_run8_eq : (box36647_13_gram350_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a098a06598648061904186a4a084a964)) = box36647_13_gram350_run8 := by decide +kernel

private def box36647_13_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram350_run8.bind (run row36647Orientation.signs 3 0x402121a0a120))).map Grid.toRows)
private def box36647_13_gram350_run16 : Option (Grid 11) := box36647_13_gram350_run16Rows.map Grid.ofRows
private theorem box36647_13_gram350_run16_eq : (box36647_13_gram350_run8.bind (run row36647Orientation.signs 3 0x402121a0a120)) = box36647_13_gram350_run16 := by decide +kernel

private theorem box36647_13_gram350_run : box36647_13_gram349_left.bind (run row36647Orientation.signs 19 0x402121a0a120a098a06598648061904186a4a084a96450614061a46542656052405240515041) = box36647_13_gram350_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x402121a0a120a098a06598648061904186a4a084a96450614061a46542656052405240515041 box36647_13_gram350_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x402121a0a120a098a06598648061904186a4a084a964 box36647_13_gram350_run8_eq (box36647_13_gram350_run16_eq))

def box36647_13_gram350 : Tree 11 := .close 19 0x402121a0a120a098a06598648061904186a4a084a96450614061a46542656052405240515041
private theorem box36647_13_gram350_checked : box36647_13_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram349_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram350_run (by decide +kernel)

private def box36647_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram349_right.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a1652165406586948194986495649164615464524251))).map Grid.toRows)
private def box36647_13_gram351_run0 : Option (Grid 11) := box36647_13_gram351_run0Rows.map Grid.ofRows
private theorem box36647_13_gram351_run0_eq : (box36647_13_gram349_right.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a1652165406586948194986495649164615464524251)) = box36647_13_gram351_run0 := by decide +kernel

private def box36647_13_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram351_run0.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a16521654065))).map Grid.toRows)
private def box36647_13_gram351_run8 : Option (Grid 11) := box36647_13_gram351_run8Rows.map Grid.ofRows
private theorem box36647_13_gram351_run8_eq : (box36647_13_gram351_run0.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a16521654065)) = box36647_13_gram351_run8 := by decide +kernel

private def box36647_13_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram351_run8.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a190415021))).map Grid.toRows)
private def box36647_13_gram351_run16 : Option (Grid 11) := box36647_13_gram351_run16Rows.map Grid.ofRows
private theorem box36647_13_gram351_run16_eq : (box36647_13_gram351_run8.bind (run row36647Orientation.signs 8 0x209882a68096928690869085986485648073874286a190415021)) = box36647_13_gram351_run16 := by decide +kernel

private def box36647_13_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram351_run16.bind (run row36647Orientation.signs 5 0x209882a6809692869086))).map Grid.toRows)
private def box36647_13_gram351_run24 : Option (Grid 11) := box36647_13_gram351_run24Rows.map Grid.ofRows
private theorem box36647_13_gram351_run24_eq : (box36647_13_gram351_run16.bind (run row36647Orientation.signs 5 0x209882a6809692869086)) = box36647_13_gram351_run24 := by decide +kernel

private theorem box36647_13_gram351_run : box36647_13_gram349_right.bind (run row36647Orientation.signs 29 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a1652165406586948194986495649164615464524251) = box36647_13_gram351_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a1652165406586948194986495649164615464524251 box36647_13_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a16521654065 box36647_13_gram351_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x209882a68096928690869085986485648073874286a190415021 box36647_13_gram351_run16_eq (box36647_13_gram351_run24_eq)))

def box36647_13_gram351 : Tree 11 := .close 29 0x209882a68096928690869085986485648073874286a1904150218610821081a674954265a1652165406586948194986495649164615464524251
private theorem box36647_13_gram351_checked : box36647_13_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram349_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram351_run (by decide +kernel)

def box36647_13_gram349 : Tree 11 := .split 15 0x806182a686a460525061a465a2654265a165216581949164615260525061 4 5 (14568752610477) box36647_13_gram350 box36647_13_gram351
private theorem box36647_13_gram349_checked : box36647_13_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram348_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram349_run box36647_13_gram349_left_eq box36647_13_gram349_right_eq box36647_13_gram350_checked box36647_13_gram351_checked

private def box36647_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram348_right.bind (run row36647Orientation.signs 8 0x806160525061406586a48194916461526052a465a265426521659564))).map Grid.toRows)
private def box36647_13_gram352_run0 : Option (Grid 11) := box36647_13_gram352_run0Rows.map Grid.ofRows
private theorem box36647_13_gram352_run0_eq : (box36647_13_gram348_right.bind (run row36647Orientation.signs 8 0x806160525061406586a48194916461526052a465a265426521659564)) = box36647_13_gram352_run0 := by decide +kernel

private def box36647_13_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram352_run0.bind (run row36647Orientation.signs 6 0x806160525061406586a48194))).map Grid.toRows)
private def box36647_13_gram352_run8 : Option (Grid 11) := box36647_13_gram352_run8Rows.map Grid.ofRows
private theorem box36647_13_gram352_run8_eq : (box36647_13_gram352_run0.bind (run row36647Orientation.signs 6 0x806160525061406586a48194)) = box36647_13_gram352_run8 := by decide +kernel

private theorem box36647_13_gram352_run : box36647_13_gram348_right.bind (run row36647Orientation.signs 14 0x806160525061406586a48194916461526052a465a265426521659564) = box36647_13_gram352_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x806160525061406586a48194916461526052a465a265426521659564 box36647_13_gram352_run0_eq (box36647_13_gram352_run8_eq)

private def box36647_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram352_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram352_left : Option (Grid 11) := box36647_13_gram352_leftRows.map Grid.ofRows
private theorem box36647_13_gram352_left_eq : splitChild? row36647Orientation.signs box36647_13_gram352_run8 0 0 4 5 (14568752610477) false = box36647_13_gram352_left := by decide +kernel

private def box36647_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram352_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram352_right : Option (Grid 11) := box36647_13_gram352_rightRows.map Grid.ofRows
private theorem box36647_13_gram352_right_eq : splitChild? row36647Orientation.signs box36647_13_gram352_run8 0 0 4 5 (14568752610477) true = box36647_13_gram352_right := by decide +kernel

private def box36647_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram352_left.bind (run row36647Orientation.signs 8 0x80619041a084406186a44052a0615061a465426560525041))).map Grid.toRows)
private def box36647_13_gram353_run0 : Option (Grid 11) := box36647_13_gram353_run0Rows.map Grid.ofRows
private theorem box36647_13_gram353_run0_eq : (box36647_13_gram352_left.bind (run row36647Orientation.signs 8 0x80619041a084406186a44052a0615061a465426560525041)) = box36647_13_gram353_run0 := by decide +kernel

private def box36647_13_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram353_run0.bind (run row36647Orientation.signs 4 0x80619041a0844061))).map Grid.toRows)
private def box36647_13_gram353_run8 : Option (Grid 11) := box36647_13_gram353_run8Rows.map Grid.ofRows
private theorem box36647_13_gram353_run8_eq : (box36647_13_gram353_run0.bind (run row36647Orientation.signs 4 0x80619041a0844061)) = box36647_13_gram353_run8 := by decide +kernel

private theorem box36647_13_gram353_run : box36647_13_gram352_left.bind (run row36647Orientation.signs 12 0x80619041a084406186a44052a0615061a465426560525041) = box36647_13_gram353_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x80619041a084406186a44052a0615061a465426560525041 box36647_13_gram353_run0_eq (box36647_13_gram353_run8_eq)

private def box36647_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram353_run8 0 0 4 6 (-156913523330732) false).map Grid.toRows)
private def box36647_13_gram353_left : Option (Grid 11) := box36647_13_gram353_leftRows.map Grid.ofRows
private theorem box36647_13_gram353_left_eq : splitChild? row36647Orientation.signs box36647_13_gram353_run8 0 0 4 6 (-156913523330732) false = box36647_13_gram353_left := by decide +kernel

private def box36647_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram353_run8 0 0 4 6 (-156913523330732) true).map Grid.toRows)
private def box36647_13_gram353_right : Option (Grid 11) := box36647_13_gram353_rightRows.map Grid.ofRows
private theorem box36647_13_gram353_right_eq : splitChild? row36647Orientation.signs box36647_13_gram353_run8 0 0 4 6 (-156913523330732) true = box36647_13_gram353_right := by decide +kernel

private def box36647_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram353_left.bind (run row36647Orientation.signs 4 0x21a0a098a9649864))).map Grid.toRows)
private def box36647_13_gram354_run0 : Option (Grid 11) := box36647_13_gram354_run0Rows.map Grid.ofRows
private theorem box36647_13_gram354_run0_eq : (box36647_13_gram353_left.bind (run row36647Orientation.signs 4 0x21a0a098a9649864)) = box36647_13_gram354_run0 := by decide +kernel

private theorem box36647_13_gram354_run : box36647_13_gram353_left.bind (run row36647Orientation.signs 4 0x21a0a098a9649864) = box36647_13_gram354_run0 :=
  box36647_13_gram354_run0_eq

def box36647_13_gram354 : Tree 11 := .close 4 0x21a0a098a9649864
private theorem box36647_13_gram354_checked : box36647_13_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram353_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram354_run (by decide +kernel)

private def box36647_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram353_right.bind (run row36647Orientation.signs 7 0x21a0a098809621656194a9649864))).map Grid.toRows)
private def box36647_13_gram355_run0 : Option (Grid 11) := box36647_13_gram355_run0Rows.map Grid.ofRows
private theorem box36647_13_gram355_run0_eq : (box36647_13_gram353_right.bind (run row36647Orientation.signs 7 0x21a0a098809621656194a9649864)) = box36647_13_gram355_run0 := by decide +kernel

private theorem box36647_13_gram355_run : box36647_13_gram353_right.bind (run row36647Orientation.signs 7 0x21a0a098809621656194a9649864) = box36647_13_gram355_run0 :=
  box36647_13_gram355_run0_eq

def box36647_13_gram355 : Tree 11 := .close 7 0x21a0a098809621656194a9649864
private theorem box36647_13_gram355_checked : box36647_13_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram353_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram355_run (by decide +kernel)

def box36647_13_gram353 : Tree 11 := .split 12 0x80619041a084406186a44052a0615061a465426560525041 4 6 (-156913523330732) box36647_13_gram354 box36647_13_gram355
private theorem box36647_13_gram353_checked : box36647_13_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram352_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram353_run box36647_13_gram353_left_eq box36647_13_gram353_right_eq box36647_13_gram354_checked box36647_13_gram355_checked

private def box36647_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram352_right.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a964986491649254915421546452405242519541))).map Grid.toRows)
private def box36647_13_gram356_run0 : Option (Grid 11) := box36647_13_gram356_run0Rows.map Grid.ofRows
private theorem box36647_13_gram356_run0_eq : (box36647_13_gram352_right.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a964986491649254915421546452405242519541)) = box36647_13_gram356_run0 := by decide +kernel

private def box36647_13_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram356_run0.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a9649864))).map Grid.toRows)
private def box36647_13_gram356_run8 : Option (Grid 11) := box36647_13_gram356_run8Rows.map Grid.ofRows
private theorem box36647_13_gram356_run8_eq : (box36647_13_gram356_run0.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a9649864)) = box36647_13_gram356_run8 := by decide +kernel

private def box36647_13_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram356_run8.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a6))).map Grid.toRows)
private def box36647_13_gram356_run16 : Option (Grid 11) := box36647_13_gram356_run16Rows.map Grid.ofRows
private theorem box36647_13_gram356_run16_eq : (box36647_13_gram356_run8.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a6)) = box36647_13_gram356_run16 := by decide +kernel

private def box36647_13_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram356_run16.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a061))).map Grid.toRows)
private def box36647_13_gram356_run24 : Option (Grid 11) := box36647_13_gram356_run24Rows.map Grid.ofRows
private theorem box36647_13_gram356_run24_eq : (box36647_13_gram356_run16.bind (run row36647Orientation.signs 8 0xa0988096908686a5a9649864a48264526052854286a1a061)) = box36647_13_gram356_run24 := by decide +kernel

private def box36647_13_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram356_run24.bind (run row36647Orientation.signs 4 0xa0988096908686a5))).map Grid.toRows)
private def box36647_13_gram356_run32 : Option (Grid 11) := box36647_13_gram356_run32Rows.map Grid.ofRows
private theorem box36647_13_gram356_run32_eq : (box36647_13_gram356_run24.bind (run row36647Orientation.signs 4 0xa0988096908686a5)) = box36647_13_gram356_run32 := by decide +kernel

private theorem box36647_13_gram356_run : box36647_13_gram352_right.bind (run row36647Orientation.signs 36 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a964986491649254915421546452405242519541) = box36647_13_gram356_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a964986491649254915421546452405242519541 box36647_13_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a9649864 box36647_13_gram356_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a6 box36647_13_gram356_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa0988096908686a5a9649864a48264526052854286a1a061 box36647_13_gram356_run24_eq (box36647_13_gram356_run32_eq))))

def box36647_13_gram356 : Tree 11 := .close 36 0xa0988096908686a5a9649864a48264526052854286a1a0615061904140218610821082a985a682a681a64265a165869481946194a964986491649254915421546452405242519541
private theorem box36647_13_gram356_checked : box36647_13_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram356_run (by decide +kernel)

def box36647_13_gram352 : Tree 11 := .split 14 0x806160525061406586a48194916461526052a465a265426521659564 4 5 (14568752610477) box36647_13_gram353 box36647_13_gram356
private theorem box36647_13_gram352_checked : box36647_13_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram348_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram352_run box36647_13_gram352_left_eq box36647_13_gram352_right_eq box36647_13_gram353_checked box36647_13_gram356_checked

def box36647_13_gram348 : Tree 11 := .split 7 0xa062605250612165619498649164 5 6 (138346814106349) box36647_13_gram349 box36647_13_gram352
private theorem box36647_13_gram348_checked : box36647_13_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram338_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram348_run box36647_13_gram348_left_eq box36647_13_gram348_right_eq box36647_13_gram349_checked box36647_13_gram352_checked

def box36647_13_gram338 : Tree 11 := .split 5 0x615243a821a6a465a265 4 6 (-163102426405526) box36647_13_gram339 box36647_13_gram348
theorem box36647_13_gram338_checked : box36647_13_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram322_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram338_run box36647_13_gram338_left_eq box36647_13_gram338_right_eq box36647_13_gram339_checked box36647_13_gram348_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
