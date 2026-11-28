module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram29_left.bind (run row12184Orientation.signs 2 0xb0a5a075))).map Grid.toRows)
private def box12184_15_gram30_run0 : Option (Grid 12) := box12184_15_gram30_run0Rows.map Grid.ofRows
private theorem box12184_15_gram30_run0_eq : (box12184_15_gram29_left.bind (run row12184Orientation.signs 2 0xb0a5a075)) = box12184_15_gram30_run0 := by decide +kernel

private theorem box12184_15_gram30_run : box12184_15_gram29_left.bind (run row12184Orientation.signs 2 0xb0a5a075) = box12184_15_gram30_run0 :=
  box12184_15_gram30_run0_eq

private def box12184_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram30_run0 0 0 0 7 (99733248854096) false).map Grid.toRows)
private def box12184_15_gram30_left : Option (Grid 12) := box12184_15_gram30_leftRows.map Grid.ofRows
private theorem box12184_15_gram30_left_eq : splitChild? row12184Orientation.signs box12184_15_gram30_run0 0 0 0 7 (99733248854096) false = box12184_15_gram30_left := by decide +kernel

private def box12184_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram30_run0 0 0 0 7 (99733248854096) true).map Grid.toRows)
private def box12184_15_gram30_right : Option (Grid 12) := box12184_15_gram30_rightRows.map Grid.ofRows
private theorem box12184_15_gram30_right_eq : splitChild? row12184Orientation.signs box12184_15_gram30_run0 0 0 0 7 (99733248854096) true = box12184_15_gram30_right := by decide +kernel

private def box12184_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram30_left.bind (run row12184Orientation.signs 7 0x87b08730b0757083807387b0b075))).map Grid.toRows)
private def box12184_15_gram31_run0 : Option (Grid 12) := box12184_15_gram31_run0Rows.map Grid.ofRows
private theorem box12184_15_gram31_run0_eq : (box12184_15_gram30_left.bind (run row12184Orientation.signs 7 0x87b08730b0757083807387b0b075)) = box12184_15_gram31_run0 := by decide +kernel

private theorem box12184_15_gram31_run : box12184_15_gram30_left.bind (run row12184Orientation.signs 7 0x87b08730b0757083807387b0b075) = box12184_15_gram31_run0 :=
  box12184_15_gram31_run0_eq

def box12184_15_gram31 : Tree 12 := .close 7 0x87b08730b0757083807387b0b075
private theorem box12184_15_gram31_checked : box12184_15_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram31_run (by decide +kernel)

private def box12184_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram30_right.bind (run row12184Orientation.signs 10 0x53b7b387817387b0b07561205120b0a5a0757130))).map Grid.toRows)
private def box12184_15_gram32_run0 : Option (Grid 12) := box12184_15_gram32_run0Rows.map Grid.ofRows
private theorem box12184_15_gram32_run0_eq : (box12184_15_gram30_right.bind (run row12184Orientation.signs 10 0x53b7b387817387b0b07561205120b0a5a0757130)) = box12184_15_gram32_run0 := by decide +kernel

private theorem box12184_15_gram32_run : box12184_15_gram30_right.bind (run row12184Orientation.signs 10 0x53b7b387817387b0b07561205120b0a5a0757130) = box12184_15_gram32_run0 :=
  box12184_15_gram32_run0_eq

private def box12184_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram32_run0 0 0 0 5 (175982141581469) false).map Grid.toRows)
private def box12184_15_gram32_left : Option (Grid 12) := box12184_15_gram32_leftRows.map Grid.ofRows
private theorem box12184_15_gram32_left_eq : splitChild? row12184Orientation.signs box12184_15_gram32_run0 0 0 0 5 (175982141581469) false = box12184_15_gram32_left := by decide +kernel

private def box12184_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram32_run0 0 0 0 5 (175982141581469) true).map Grid.toRows)
private def box12184_15_gram32_right : Option (Grid 12) := box12184_15_gram32_rightRows.map Grid.ofRows
private theorem box12184_15_gram32_right_eq : splitChild? row12184Orientation.signs box12184_15_gram32_run0 0 0 0 5 (175982141581469) true = box12184_15_gram32_right := by decide +kernel

private def box12184_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram32_left.bind (run row12184Orientation.signs 11 0x40b1b183807340a187b0b375a175b075537051705310))).map Grid.toRows)
private def box12184_15_gram33_run0 : Option (Grid 12) := box12184_15_gram33_run0Rows.map Grid.ofRows
private theorem box12184_15_gram33_run0_eq : (box12184_15_gram32_left.bind (run row12184Orientation.signs 11 0x40b1b183807340a187b0b375a175b075537051705310)) = box12184_15_gram33_run0 := by decide +kernel

private theorem box12184_15_gram33_run : box12184_15_gram32_left.bind (run row12184Orientation.signs 11 0x40b1b183807340a187b0b375a175b075537051705310) = box12184_15_gram33_run0 :=
  box12184_15_gram33_run0_eq

private def box12184_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram33_run0 0 0 0 7 (110729809733630) false).map Grid.toRows)
private def box12184_15_gram33_left : Option (Grid 12) := box12184_15_gram33_leftRows.map Grid.ofRows
private theorem box12184_15_gram33_left_eq : splitChild? row12184Orientation.signs box12184_15_gram33_run0 0 0 0 7 (110729809733630) false = box12184_15_gram33_left := by decide +kernel

private def box12184_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram33_run0 0 0 0 7 (110729809733630) true).map Grid.toRows)
private def box12184_15_gram33_right : Option (Grid 12) := box12184_15_gram33_rightRows.map Grid.ofRows
private theorem box12184_15_gram33_right_eq : splitChild? row12184Orientation.signs box12184_15_gram33_run0 0 0 0 7 (110729809733630) true = box12184_15_gram33_right := by decide +kernel

private def box12184_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram33_left.bind (run row12184Orientation.signs 5 0x807387b0b075708387b0))).map Grid.toRows)
private def box12184_15_gram34_run0 : Option (Grid 12) := box12184_15_gram34_run0Rows.map Grid.ofRows
private theorem box12184_15_gram34_run0_eq : (box12184_15_gram33_left.bind (run row12184Orientation.signs 5 0x807387b0b075708387b0)) = box12184_15_gram34_run0 := by decide +kernel

private theorem box12184_15_gram34_run : box12184_15_gram33_left.bind (run row12184Orientation.signs 5 0x807387b0b075708387b0) = box12184_15_gram34_run0 :=
  box12184_15_gram34_run0_eq

def box12184_15_gram34 : Tree 12 := .close 5 0x807387b0b075708387b0
private theorem box12184_15_gram34_checked : box12184_15_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram34_run (by decide +kernel)

private def box12184_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram33_right.bind (run row12184Orientation.signs 32 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a740b6a67561b461a4b1838073607240a1a6716571725187b064b061702170a8b7a1b751b7a675b375b175b075a075607560727251537051702170725087307130))).map Grid.toRows)
private def box12184_15_gram35_run0 : Option (Grid 12) := box12184_15_gram35_run0Rows.map Grid.ofRows
private theorem box12184_15_gram35_run0_eq : (box12184_15_gram33_right.bind (run row12184Orientation.signs 32 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a740b6a67561b461a4b1838073607240a1a6716571725187b064b061702170a8b7a1b751b7a675b375b175b075a075607560727251537051702170725087307130)) = box12184_15_gram35_run0 := by decide +kernel

private def box12184_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram35_run0.bind (run row12184Orientation.signs 21 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a7))).map Grid.toRows)
private def box12184_15_gram35_run32 : Option (Grid 12) := box12184_15_gram35_run32Rows.map Grid.ofRows
private theorem box12184_15_gram35_run32_eq : (box12184_15_gram35_run0.bind (run row12184Orientation.signs 21 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a7)) = box12184_15_gram35_run32 := by decide +kernel

private theorem box12184_15_gram35_run : box12184_15_gram33_right.bind (run row12184Orientation.signs 53 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a740b6a67561b461a4b1838073607240a1a6716571725187b064b061702170a8b7a1b751b7a675b375b175b075a075607560727251537051702170725087307130) = box12184_15_gram35_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a740b6a67561b461a4b1838073607240a1a6716571725187b064b061702170a8b7a1b751b7a675b375b175b075a075607560727251537051702170725087307130 box12184_15_gram35_run0_eq (box12184_15_gram35_run32_eq)

def box12184_15_gram35 : Tree 12 := .close 53 0x3210217661a4725164b032706498b6a786a78496a67540a1652164b084a086708730a8b7a1b751b786a740b6a67561b461a4b1838073607240a1a6716571725187b064b061702170a8b7a1b751b7a675b375b175b075a075607560727251537051702170725087307130
private theorem box12184_15_gram35_checked : box12184_15_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram35_run (by decide +kernel)

def box12184_15_gram33 : Tree 12 := .split 11 0x40b1b183807340a187b0b375a175b075537051705310 0 7 (110729809733630) box12184_15_gram34 box12184_15_gram35
private theorem box12184_15_gram33_checked : box12184_15_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram33_run box12184_15_gram33_left_eq box12184_15_gram33_right_eq box12184_15_gram34_checked box12184_15_gram35_checked

private def box12184_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram32_right.bind (run row12184Orientation.signs 4 0xb183b07560755120))).map Grid.toRows)
private def box12184_15_gram36_run0 : Option (Grid 12) := box12184_15_gram36_run0Rows.map Grid.ofRows
private theorem box12184_15_gram36_run0_eq : (box12184_15_gram32_right.bind (run row12184Orientation.signs 4 0xb183b07560755120)) = box12184_15_gram36_run0 := by decide +kernel

private theorem box12184_15_gram36_run : box12184_15_gram32_right.bind (run row12184Orientation.signs 4 0xb183b07560755120) = box12184_15_gram36_run0 :=
  box12184_15_gram36_run0_eq

private def box12184_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram36_run0 0 0 0 7 (110729809733630) false).map Grid.toRows)
private def box12184_15_gram36_left : Option (Grid 12) := box12184_15_gram36_leftRows.map Grid.ofRows
private theorem box12184_15_gram36_left_eq : splitChild? row12184Orientation.signs box12184_15_gram36_run0 0 0 0 7 (110729809733630) false = box12184_15_gram36_left := by decide +kernel

private def box12184_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram36_run0 0 0 0 7 (110729809733630) true).map Grid.toRows)
private def box12184_15_gram36_right : Option (Grid 12) := box12184_15_gram36_rightRows.map Grid.ofRows
private theorem box12184_15_gram36_right_eq : splitChild? row12184Orientation.signs box12184_15_gram36_run0 0 0 0 7 (110729809733630) true = box12184_15_gram36_right := by decide +kernel

private def box12184_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram36_left.bind (run row12184Orientation.signs 32 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b785b7a1b7b6a786a7b18740b6a6758073607240a1a6716571725187b064b0617021708730a1b7b175b075a075b18380736072725187b0b3705170217072507130))).map Grid.toRows)
private def box12184_15_gram37_run0 : Option (Grid 12) := box12184_15_gram37_run0Rows.map Grid.ofRows
private theorem box12184_15_gram37_run0_eq : (box12184_15_gram36_left.bind (run row12184Orientation.signs 32 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b785b7a1b7b6a786a7b18740b6a6758073607240a1a6716571725187b064b0617021708730a1b7b175b075a075b18380736072725187b0b3705170217072507130)) = box12184_15_gram37_run0 := by decide +kernel

private def box12184_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram37_run0.bind (run row12184Orientation.signs 21 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b7))).map Grid.toRows)
private def box12184_15_gram37_run32 : Option (Grid 12) := box12184_15_gram37_run32Rows.map Grid.ofRows
private theorem box12184_15_gram37_run32_eq : (box12184_15_gram37_run0.bind (run row12184Orientation.signs 21 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b7)) = box12184_15_gram37_run32 := by decide +kernel

private theorem box12184_15_gram37_run : box12184_15_gram36_left.bind (run row12184Orientation.signs 53 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b785b7a1b7b6a786a7b18740b6a6758073607240a1a6716571725187b064b0617021708730a1b7b175b075a075b18380736072725187b0b3705170217072507130) = box12184_15_gram37_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b785b7a1b7b6a786a7b18740b6a6758073607240a1a6716571725187b064b0617021708730a1b7b175b075a075b18380736072725187b0b3705170217072507130 box12184_15_gram37_run0_eq (box12184_15_gram37_run32_eq)

def box12184_15_gram37 : Tree 12 := .close 53 0xa162a64164b021706498a1b786a7b1878496a28561a440a1a67164b084a086708570827061708730a8b785b7a1b7b6a786a7b18740b6a6758073607240a1a6716571725187b064b0617021708730a1b7b175b075a075b18380736072725187b0b3705170217072507130
private theorem box12184_15_gram37_checked : box12184_15_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram37_run (by decide +kernel)

private def box12184_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram36_right.bind (run row12184Orientation.signs 23 0x637561b464b040a163708730a1b7b18380736052657187b0b375b1756175b075a075607543715370617051707130))).map Grid.toRows)
private def box12184_15_gram38_run0 : Option (Grid 12) := box12184_15_gram38_run0Rows.map Grid.ofRows
private theorem box12184_15_gram38_run0_eq : (box12184_15_gram36_right.bind (run row12184Orientation.signs 23 0x637561b464b040a163708730a1b7b18380736052657187b0b375b1756175b075a075607543715370617051707130)) = box12184_15_gram38_run0 := by decide +kernel

private theorem box12184_15_gram38_run : box12184_15_gram36_right.bind (run row12184Orientation.signs 23 0x637561b464b040a163708730a1b7b18380736052657187b0b375b1756175b075a075607543715370617051707130) = box12184_15_gram38_run0 :=
  box12184_15_gram38_run0_eq

private def box12184_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram38_run0 0 0 0 5 (181601594259464) false).map Grid.toRows)
private def box12184_15_gram38_left : Option (Grid 12) := box12184_15_gram38_leftRows.map Grid.ofRows
private theorem box12184_15_gram38_left_eq : splitChild? row12184Orientation.signs box12184_15_gram38_run0 0 0 0 5 (181601594259464) false = box12184_15_gram38_left := by decide +kernel

private def box12184_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram38_run0 0 0 0 5 (181601594259464) true).map Grid.toRows)
private def box12184_15_gram38_right : Option (Grid 12) := box12184_15_gram38_rightRows.map Grid.ofRows
private theorem box12184_15_gram38_right_eq : splitChild? row12184Orientation.signs box12184_15_gram38_run0 0 0 0 5 (181601594259464) true = box12184_15_gram38_right := by decide +kernel

private def box12184_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram38_left.bind (run row12184Orientation.signs 32 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1652164b0b4a084a086708730a1b7b6a786a740b661a4b183807340a1a8b087b0a6b064b06170a1b7a675b375b175b075a0756072652153703270517021707250))).map Grid.toRows)
private def box12184_15_gram39_run0 : Option (Grid 12) := box12184_15_gram39_run0Rows.map Grid.ofRows
private theorem box12184_15_gram39_run0_eq : (box12184_15_gram38_left.bind (run row12184Orientation.signs 32 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1652164b0b4a084a086708730a1b7b6a786a740b661a4b183807340a1a8b087b0a6b064b06170a1b7a675b375b175b075a0756072652153703270517021707250)) = box12184_15_gram39_run0 := by decide +kernel

private def box12184_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram39_run0.bind (run row12184Orientation.signs 12 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1))).map Grid.toRows)
private def box12184_15_gram39_run32 : Option (Grid 12) := box12184_15_gram39_run32Rows.map Grid.ofRows
private theorem box12184_15_gram39_run32_eq : (box12184_15_gram39_run0.bind (run row12184Orientation.signs 12 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1)) = box12184_15_gram39_run32 := by decide +kernel

private theorem box12184_15_gram39_run : box12184_15_gram38_left.bind (run row12184Orientation.signs 44 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1652164b0b4a084a086708730a1b7b6a786a740b661a4b183807340a1a8b087b0a6b064b06170a1b7a675b375b175b075a0756072652153703270517021707250) = box12184_15_gram39_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1652164b0b4a084a086708730a1b7b6a786a740b661a4b183807340a1a8b087b0a6b064b06170a1b7a675b375b175b075a0756072652153703270517021707250 box12184_15_gram39_run0_eq (box12184_15_gram39_run32_eq)

def box12184_15_gram39 : Tree 12 := .close 44 0x3210217661a464b0b4a06498b6a786a740b68496a67540a1652164b0b4a084a086708730a1b7b6a786a740b661a4b183807340a1a8b087b0a6b064b06170a1b7a675b375b175b075a0756072652153703270517021707250
private theorem box12184_15_gram39_checked : box12184_15_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram39_run (by decide +kernel)

private def box12184_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram38_right.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b064b0b6a786a7b2a5a67561a490a4a9648073653240a187b0a6b064b0b2a063706170a250a1b7a6756375b175b075a07560756072653253703270517021707250))).map Grid.toRows)
private def box12184_15_gram40_run0 : Option (Grid 12) := box12184_15_gram40_run0Rows.map Grid.ofRows
private theorem box12184_15_gram40_run0_eq : (box12184_15_gram38_right.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b064b0b6a786a7b2a5a67561a490a4a9648073653240a187b0a6b064b0b2a063706170a250a1b7a6756375b175b075a07560756072653253703270517021707250)) = box12184_15_gram40_run0 := by decide +kernel

private def box12184_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram40_run0.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b0))).map Grid.toRows)
private def box12184_15_gram40_run32 : Option (Grid 12) := box12184_15_gram40_run32Rows.map Grid.ofRows
private theorem box12184_15_gram40_run32_eq : (box12184_15_gram40_run0.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b0)) = box12184_15_gram40_run32 := by decide +kernel

private def box12184_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram40_run32.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261))).map Grid.toRows)
private def box12184_15_gram40_run64 : Option (Grid 12) := box12184_15_gram40_run64Rows.map Grid.ofRows
private theorem box12184_15_gram40_run64_eq : (box12184_15_gram40_run32.bind (run row12184Orientation.signs 32 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261)) = box12184_15_gram40_run64 := by decide +kernel

private def box12184_15_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram40_run64.bind (run row12184Orientation.signs 13 0x65416521617021705120721064988496217661a4869454a36072))).map Grid.toRows)
private def box12184_15_gram40_run96 : Option (Grid 12) := box12184_15_gram40_run96Rows.map Grid.ofRows
private theorem box12184_15_gram40_run96_eq : (box12184_15_gram40_run64.bind (run row12184Orientation.signs 13 0x65416521617021705120721064988496217661a4869454a36072)) = box12184_15_gram40_run96 := by decide +kernel

private theorem box12184_15_gram40_run : box12184_15_gram38_right.bind (run row12184Orientation.signs 109 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b064b0b6a786a7b2a5a67561a490a4a9648073653240a187b0a6b064b0b2a063706170a250a1b7a6756375b175b075a07560756072653253703270517021707250) = box12184_15_gram40_run96 :=
  run_from_eq row12184Orientation.signs 32 77 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b064b0b6a786a7b2a5a67561a490a4a9648073653240a187b0a6b064b0b2a063706170a250a1b7a6756375b175b075a07560756072653253703270517021707250 box12184_15_gram40_run0_eq (run_from_eq row12184Orientation.signs 32 45 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b0 box12184_15_gram40_run32_eq (run_from_eq row12184Orientation.signs 32 13 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261 box12184_15_gram40_run64_eq (box12184_15_gram40_run96_eq)))

def box12184_15_gram40 : Tree 12 := .close 109 0x65416521617021705120721064988496217661a4869454a360727261432186b064b0b4a084a042a0327021706498b6a742b640b68496a67561a460727261652186b064b0b4a084a06170217086b9b6a740b6a67561a460727261652164b0b4a0b980b6a740b64276a67561a47453906260717451652164b0b4a054a0b6a792b640b6a67561a4652164b0b4a0b6a740b6b986a67561a46521a8b064b0b6a786a7b2a5a67561a490a4a9648073653240a187b0a6b064b0b2a063706170a250a1b7a6756375b175b075a07560756072653253703270517021707250
private theorem box12184_15_gram40_checked : box12184_15_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram40_run (by decide +kernel)

def box12184_15_gram38 : Tree 12 := .split 23 0x637561b464b040a163708730a1b7b18380736052657187b0b375b1756175b075a075607543715370617051707130 0 5 (181601594259464) box12184_15_gram39 box12184_15_gram40
private theorem box12184_15_gram38_checked : box12184_15_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram38_run box12184_15_gram38_left_eq box12184_15_gram38_right_eq box12184_15_gram39_checked box12184_15_gram40_checked

def box12184_15_gram36 : Tree 12 := .split 4 0xb183b07560755120 0 7 (110729809733630) box12184_15_gram37 box12184_15_gram38
private theorem box12184_15_gram36_checked : box12184_15_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram36_run box12184_15_gram36_left_eq box12184_15_gram36_right_eq box12184_15_gram37_checked box12184_15_gram38_checked

def box12184_15_gram32 : Tree 12 := .split 10 0x53b7b387817387b0b07561205120b0a5a0757130 0 5 (175982141581469) box12184_15_gram33 box12184_15_gram36
private theorem box12184_15_gram32_checked : box12184_15_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram32_run box12184_15_gram32_left_eq box12184_15_gram32_right_eq box12184_15_gram33_checked box12184_15_gram36_checked

def box12184_15_gram30 : Tree 12 := .split 2 0xb0a5a075 0 7 (99733248854096) box12184_15_gram31 box12184_15_gram32
theorem box12184_15_gram30_checked : box12184_15_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram30_run box12184_15_gram30_left_eq box12184_15_gram30_right_eq box12184_15_gram31_checked box12184_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
