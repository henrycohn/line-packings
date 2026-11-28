module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531))).map Grid.toRows)
private def box18909_6_gram2_run0 : Option (Grid 12) := box18909_6_gram2_run0Rows.map Grid.ofRows
private theorem box18909_6_gram2_run0_eq : (box18909_6_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531)) = box18909_6_gram2_run0 := by decide +kernel

private theorem box18909_6_gram2_run : box18909_6_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531) = box18909_6_gram2_run0 :=
  box18909_6_gram2_run0_eq

private def box18909_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram2_run0 0 0 5 9 (12264071242818) false).map Grid.toRows)
private def box18909_6_gram2_left : Option (Grid 12) := box18909_6_gram2_leftRows.map Grid.ofRows
private theorem box18909_6_gram2_left_eq : splitChild? row18909Orientation.signs box18909_6_gram2_run0 0 0 5 9 (12264071242818) false = box18909_6_gram2_left := by decide +kernel

private def box18909_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram2_run0 0 0 5 9 (12264071242818) true).map Grid.toRows)
private def box18909_6_gram2_right : Option (Grid 12) := box18909_6_gram2_rightRows.map Grid.ofRows
private theorem box18909_6_gram2_right_eq : splitChild? row18909Orientation.signs box18909_6_gram2_run0 0 0 5 9 (12264071242818) true = box18909_6_gram2_right := by decide +kernel

private def box18909_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram2_left.bind (run row18909Orientation.signs 15 0x503191532153539191536052539185415431503143959153549153919351))).map Grid.toRows)
private def box18909_6_gram3_run0 : Option (Grid 12) := box18909_6_gram3_run0Rows.map Grid.ofRows
private theorem box18909_6_gram3_run0_eq : (box18909_6_gram2_left.bind (run row18909Orientation.signs 15 0x503191532153539191536052539185415431503143959153549153919351)) = box18909_6_gram3_run0 := by decide +kernel

private theorem box18909_6_gram3_run : box18909_6_gram2_left.bind (run row18909Orientation.signs 15 0x503191532153539191536052539185415431503143959153549153919351) = box18909_6_gram3_run0 :=
  box18909_6_gram3_run0_eq

private def box18909_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram3_run0 0 0 5 9 (-10293799464154) false).map Grid.toRows)
private def box18909_6_gram3_left : Option (Grid 12) := box18909_6_gram3_leftRows.map Grid.ofRows
private theorem box18909_6_gram3_left_eq : splitChild? row18909Orientation.signs box18909_6_gram3_run0 0 0 5 9 (-10293799464154) false = box18909_6_gram3_left := by decide +kernel

private def box18909_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram3_run0 0 0 5 9 (-10293799464154) true).map Grid.toRows)
private def box18909_6_gram3_right : Option (Grid 12) := box18909_6_gram3_rightRows.map Grid.ofRows
private theorem box18909_6_gram3_right_eq : splitChild? row18909Orientation.signs box18909_6_gram3_run0 0 0 5 9 (-10293799464154) true = box18909_6_gram3_right := by decide +kernel

private def box18909_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram3_left.bind (run row18909Orientation.signs 12 0x306263526052653263903210659321539053539193519051))).map Grid.toRows)
private def box18909_6_gram4_run0 : Option (Grid 12) := box18909_6_gram4_run0Rows.map Grid.ofRows
private theorem box18909_6_gram4_run0_eq : (box18909_6_gram3_left.bind (run row18909Orientation.signs 12 0x306263526052653263903210659321539053539193519051)) = box18909_6_gram4_run0 := by decide +kernel

private theorem box18909_6_gram4_run : box18909_6_gram3_left.bind (run row18909Orientation.signs 12 0x306263526052653263903210659321539053539193519051) = box18909_6_gram4_run0 :=
  box18909_6_gram4_run0_eq

def box18909_6_gram4 : Tree 12 := .close 12 0x306263526052653263903210659321539053539193519051
private theorem box18909_6_gram4_checked : box18909_6_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram4_run (by decide +kernel)

private def box18909_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram3_right.bind (run row18909Orientation.signs 32 0x54324321428082402130321082b642962196869564956195b265859461945463926398536453b5626532859182313210b296b9a56395439598539253215381436152653263903210905121303210))).map Grid.toRows)
private def box18909_6_gram5_run0 : Option (Grid 12) := box18909_6_gram5_run0Rows.map Grid.ofRows
private theorem box18909_6_gram5_run0_eq : (box18909_6_gram3_right.bind (run row18909Orientation.signs 32 0x54324321428082402130321082b642962196869564956195b265859461945463926398536453b5626532859182313210b296b9a56395439598539253215381436152653263903210905121303210)) = box18909_6_gram5_run0 := by decide +kernel

private def box18909_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram5_run0.bind (run row18909Orientation.signs 7 0x54324321428082402130321082b6))).map Grid.toRows)
private def box18909_6_gram5_run32 : Option (Grid 12) := box18909_6_gram5_run32Rows.map Grid.ofRows
private theorem box18909_6_gram5_run32_eq : (box18909_6_gram5_run0.bind (run row18909Orientation.signs 7 0x54324321428082402130321082b6)) = box18909_6_gram5_run32 := by decide +kernel

private theorem box18909_6_gram5_run : box18909_6_gram3_right.bind (run row18909Orientation.signs 39 0x54324321428082402130321082b642962196869564956195b265859461945463926398536453b5626532859182313210b296b9a56395439598539253215381436152653263903210905121303210) = box18909_6_gram5_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x54324321428082402130321082b642962196869564956195b265859461945463926398536453b5626532859182313210b296b9a56395439598539253215381436152653263903210905121303210 box18909_6_gram5_run0_eq (box18909_6_gram5_run32_eq)

def box18909_6_gram5 : Tree 12 := .close 39 0x54324321428082402130321082b642962196869564956195b265859461945463926398536453b5626532859182313210b296b9a56395439598539253215381436152653263903210905121303210
private theorem box18909_6_gram5_checked : box18909_6_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram5_run (by decide +kernel)

def box18909_6_gram3 : Tree 12 := .split 15 0x503191532153539191536052539185415431503143959153549153919351 5 9 (-10293799464154) box18909_6_gram4 box18909_6_gram5
private theorem box18909_6_gram3_checked : box18909_6_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram3_run box18909_6_gram3_left_eq box18909_6_gram3_right_eq box18909_6_gram4_checked box18909_6_gram5_checked

private def box18909_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram2_right.bind (run row18909Orientation.signs 1 0x4251))).map Grid.toRows)
private def box18909_6_gram6_run0 : Option (Grid 12) := box18909_6_gram6_run0Rows.map Grid.ofRows
private theorem box18909_6_gram6_run0_eq : (box18909_6_gram2_right.bind (run row18909Orientation.signs 1 0x4251)) = box18909_6_gram6_run0 := by decide +kernel

private theorem box18909_6_gram6_run : box18909_6_gram2_right.bind (run row18909Orientation.signs 1 0x4251) = box18909_6_gram6_run0 :=
  box18909_6_gram6_run0_eq

private def box18909_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram6_run0 0 0 1 9 (64681481740248) false).map Grid.toRows)
private def box18909_6_gram6_left : Option (Grid 12) := box18909_6_gram6_leftRows.map Grid.ofRows
private theorem box18909_6_gram6_left_eq : splitChild? row18909Orientation.signs box18909_6_gram6_run0 0 0 1 9 (64681481740248) false = box18909_6_gram6_left := by decide +kernel

private def box18909_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram6_run0 0 0 1 9 (64681481740248) true).map Grid.toRows)
private def box18909_6_gram6_right : Option (Grid 12) := box18909_6_gram6_rightRows.map Grid.ofRows
private theorem box18909_6_gram6_right_eq : splitChild? row18909Orientation.signs box18909_6_gram6_run0 0 0 1 9 (64681481740248) true = box18909_6_gram6_right := by decide +kernel

private def box18909_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram6_left.bind (run row18909Orientation.signs 2 0x75914391))).map Grid.toRows)
private def box18909_6_gram7_run0 : Option (Grid 12) := box18909_6_gram7_run0Rows.map Grid.ofRows
private theorem box18909_6_gram7_run0_eq : (box18909_6_gram6_left.bind (run row18909Orientation.signs 2 0x75914391)) = box18909_6_gram7_run0 := by decide +kernel

private theorem box18909_6_gram7_run : box18909_6_gram6_left.bind (run row18909Orientation.signs 2 0x75914391) = box18909_6_gram7_run0 :=
  box18909_6_gram7_run0_eq

private def box18909_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram7_run0 0 0 3 9 (-137564449657887) false).map Grid.toRows)
private def box18909_6_gram7_left : Option (Grid 12) := box18909_6_gram7_leftRows.map Grid.ofRows
private theorem box18909_6_gram7_left_eq : splitChild? row18909Orientation.signs box18909_6_gram7_run0 0 0 3 9 (-137564449657887) false = box18909_6_gram7_left := by decide +kernel

private def box18909_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram7_run0 0 0 3 9 (-137564449657887) true).map Grid.toRows)
private def box18909_6_gram7_right : Option (Grid 12) := box18909_6_gram7_rightRows.map Grid.ofRows
private theorem box18909_6_gram7_right_eq : splitChild? row18909Orientation.signs box18909_6_gram7_run0 0 0 3 9 (-137564449657887) true = box18909_6_gram7_right := by decide +kernel

private def box18909_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram7_left.bind (run row18909Orientation.signs 17 0x21536032935121303210985321536052859153919351503163978193539198319531))).map Grid.toRows)
private def box18909_6_gram8_run0 : Option (Grid 12) := box18909_6_gram8_run0Rows.map Grid.ofRows
private theorem box18909_6_gram8_run0_eq : (box18909_6_gram7_left.bind (run row18909Orientation.signs 17 0x21536032935121303210985321536052859153919351503163978193539198319531)) = box18909_6_gram8_run0 := by decide +kernel

private theorem box18909_6_gram8_run : box18909_6_gram7_left.bind (run row18909Orientation.signs 17 0x21536032935121303210985321536052859153919351503163978193539198319531) = box18909_6_gram8_run0 :=
  box18909_6_gram8_run0_eq

private def box18909_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram8_run0 0 0 1 9 (42372794913113) false).map Grid.toRows)
private def box18909_6_gram8_left : Option (Grid 12) := box18909_6_gram8_leftRows.map Grid.ofRows
private theorem box18909_6_gram8_left_eq : splitChild? row18909Orientation.signs box18909_6_gram8_run0 0 0 1 9 (42372794913113) false = box18909_6_gram8_left := by decide +kernel

private def box18909_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram8_run0 0 0 1 9 (42372794913113) true).map Grid.toRows)
private def box18909_6_gram8_right : Option (Grid 12) := box18909_6_gram8_rightRows.map Grid.ofRows
private theorem box18909_6_gram8_right_eq : splitChild? row18909Orientation.signs box18909_6_gram8_run0 0 0 1 9 (42372794913113) true = box18909_6_gram8_right := by decide +kernel

private def box18909_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram8_left.bind (run row18909Orientation.signs 32 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b18498539253825342532153814380436532859153919351543140316390438021303210b498619440839853215381438043605260328591659154915391439190519031213061203210))).map Grid.toRows)
private def box18909_6_gram9_run0 : Option (Grid 12) := box18909_6_gram9_run0Rows.map Grid.ofRows
private theorem box18909_6_gram9_run0_eq : (box18909_6_gram8_left.bind (run row18909Orientation.signs 32 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b18498539253825342532153814380436532859153919351543140316390438021303210b498619440839853215381438043605260328591659154915391439190519031213061203210)) = box18909_6_gram9_run0 := by decide +kernel

private def box18909_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram9_run0.bind (run row18909Orientation.signs 32 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b1849853925382534253))).map Grid.toRows)
private def box18909_6_gram9_run32 : Option (Grid 12) := box18909_6_gram9_run32Rows.map Grid.ofRows
private theorem box18909_6_gram9_run32_eq : (box18909_6_gram9_run0.bind (run row18909Orientation.signs 32 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b1849853925382534253)) = box18909_6_gram9_run32 := by decide +kernel

private def box18909_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram9_run32.bind (run row18909Orientation.signs 3 0x534243214280))).map Grid.toRows)
private def box18909_6_gram9_run64 : Option (Grid 12) := box18909_6_gram9_run64Rows.map Grid.ofRows
private theorem box18909_6_gram9_run64_eq : (box18909_6_gram9_run32.bind (run row18909Orientation.signs 3 0x534243214280)) = box18909_6_gram9_run64 := by decide +kernel

private theorem box18909_6_gram9_run : box18909_6_gram8_left.bind (run row18909Orientation.signs 67 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b18498539253825342532153814380436532859153919351543140316390438021303210b498619440839853215381438043605260328591659154915391439190519031213061203210) = box18909_6_gram9_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b18498539253825342532153814380436532859153919351543140316390438021303210b498619440839853215381438043605260328591659154915391439190519031213061203210 box18909_6_gram9_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b1849853925382534253 box18909_6_gram9_run32_eq (box18909_6_gram9_run64_eq))

def box18909_6_gram9 : Tree 12 := .close 67 0x53424321428021303210219882b64296927686957263985380436532769185915391b291b961935140314380213032106498b198b986869563956195b18498539253825342532153814380436532859153919351543140316390438021303210b498619440839853215381438043605260328591659154915391439190519031213061203210
private theorem box18909_6_gram9_checked : box18909_6_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram9_run (by decide +kernel)

private def box18909_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram8_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_6_gram10_run0 : Option (Grid 12) := box18909_6_gram10_run0Rows.map Grid.ofRows
private theorem box18909_6_gram10_run0_eq : (box18909_6_gram8_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_6_gram10_run0 := by decide +kernel

private theorem box18909_6_gram10_run : box18909_6_gram8_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_6_gram10_run0 :=
  box18909_6_gram10_run0_eq

def box18909_6_gram10 : Tree 12 := .close 1 0x9531
private theorem box18909_6_gram10_checked : box18909_6_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram10_run (by decide +kernel)

def box18909_6_gram8 : Tree 12 := .split 17 0x21536032935121303210985321536052859153919351503163978193539198319531 1 9 (42372794913113) box18909_6_gram9 box18909_6_gram10
private theorem box18909_6_gram8_checked : box18909_6_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram8_run box18909_6_gram8_left_eq box18909_6_gram8_right_eq box18909_6_gram9_checked box18909_6_gram10_checked

private def box18909_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram7_right.bind (run row18909Orientation.signs 1 0x8193))).map Grid.toRows)
private def box18909_6_gram11_run0 : Option (Grid 12) := box18909_6_gram11_run0Rows.map Grid.ofRows
private theorem box18909_6_gram11_run0_eq : (box18909_6_gram7_right.bind (run row18909Orientation.signs 1 0x8193)) = box18909_6_gram11_run0 := by decide +kernel

private theorem box18909_6_gram11_run : box18909_6_gram7_right.bind (run row18909Orientation.signs 1 0x8193) = box18909_6_gram11_run0 :=
  box18909_6_gram11_run0_eq

private def box18909_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram11_run0 0 0 5 9 (34821941949790) false).map Grid.toRows)
private def box18909_6_gram11_left : Option (Grid 12) := box18909_6_gram11_leftRows.map Grid.ofRows
private theorem box18909_6_gram11_left_eq : splitChild? row18909Orientation.signs box18909_6_gram11_run0 0 0 5 9 (34821941949790) false = box18909_6_gram11_left := by decide +kernel

private def box18909_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram11_run0 0 0 5 9 (34821941949790) true).map Grid.toRows)
private def box18909_6_gram11_right : Option (Grid 12) := box18909_6_gram11_rightRows.map Grid.ofRows
private theorem box18909_6_gram11_right_eq : splitChild? row18909Orientation.signs box18909_6_gram11_run0 0 0 5 9 (34821941949790) true = box18909_6_gram11_right := by decide +kernel

private def box18909_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram11_left.bind (run row18909Orientation.signs 32 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b986927686958195619598658594618472639853925381438541438021305496869576956495639543958195859498536532405185413210549664957693645321536532639561526532503163902130321021537591549153919051))).map Grid.toRows)
private def box18909_6_gram12_run0 : Option (Grid 12) := box18909_6_gram12_run0Rows.map Grid.ofRows
private theorem box18909_6_gram12_run0_eq : (box18909_6_gram11_left.bind (run row18909Orientation.signs 32 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b986927686958195619598658594618472639853925381438541438021305496869576956495639543958195859498536532405185413210549664957693645321536532639561526532503163902130321021537591549153919051)) = box18909_6_gram12_run0 := by decide +kernel

private def box18909_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram12_run0.bind (run row18909Orientation.signs 32 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b9869276869581956195986585946184726398539253814385414380))).map Grid.toRows)
private def box18909_6_gram12_run32 : Option (Grid 12) := box18909_6_gram12_run32Rows.map Grid.ofRows
private theorem box18909_6_gram12_run32_eq : (box18909_6_gram12_run0.bind (run row18909Orientation.signs 32 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b9869276869581956195986585946184726398539253814385414380)) = box18909_6_gram12_run32 := by decide +kernel

private def box18909_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram12_run32.bind (run row18909Orientation.signs 31 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b4869276869576956495))).map Grid.toRows)
private def box18909_6_gram12_run64 : Option (Grid 12) := box18909_6_gram12_run64Rows.map Grid.ofRows
private theorem box18909_6_gram12_run64_eq : (box18909_6_gram12_run32.bind (run row18909Orientation.signs 31 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b4869276869576956495)) = box18909_6_gram12_run64 := by decide +kernel

private theorem box18909_6_gram12_run : box18909_6_gram11_left.bind (run row18909Orientation.signs 95 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b986927686958195619598658594618472639853925381438541438021305496869576956495639543958195859498536532405185413210549664957693645321536532639561526532503163902130321021537591549153919051) = box18909_6_gram12_run64 :=
  run_from_eq row18909Orientation.signs 32 63 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b986927686958195619598658594618472639853925381438541438021305496869576956495639543958195859498536532405185413210549664957693645321536532639561526532503163902130321021537591549153919051 box18909_6_gram12_run0_eq (run_from_eq row18909Orientation.signs 32 31 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b9869276869581956195986585946184726398539253814385414380 box18909_6_gram12_run32_eq (box18909_6_gram12_run64_eq))

def box18909_6_gram12 : Tree 12 := .close 95 0x82b6b296b28686959285986585949854b243653254328591425182314321b4804280824021303210b49882b6b29642962196b096b486927686957695649581959865b265b06585946184608475639253b56265326032859121303210b598b2962196b986927686958195619598658594618472639853925381438541438021305496869576956495639543958195859498536532405185413210549664957693645321536532639561526532503163902130321021537591549153919051
private theorem box18909_6_gram12_checked : box18909_6_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram12_run (by decide +kernel)

private def box18909_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram11_right.bind (run row18909Orientation.signs 9 0x639565326395615265326390a17575939051))).map Grid.toRows)
private def box18909_6_gram13_run0 : Option (Grid 12) := box18909_6_gram13_run0Rows.map Grid.ofRows
private theorem box18909_6_gram13_run0_eq : (box18909_6_gram11_right.bind (run row18909Orientation.signs 9 0x639565326395615265326390a17575939051)) = box18909_6_gram13_run0 := by decide +kernel

private theorem box18909_6_gram13_run : box18909_6_gram11_right.bind (run row18909Orientation.signs 9 0x639565326395615265326390a17575939051) = box18909_6_gram13_run0 :=
  box18909_6_gram13_run0_eq

private def box18909_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram13_run0 0 0 1 9 (42372794913113) false).map Grid.toRows)
private def box18909_6_gram13_left : Option (Grid 12) := box18909_6_gram13_leftRows.map Grid.ofRows
private theorem box18909_6_gram13_left_eq : splitChild? row18909Orientation.signs box18909_6_gram13_run0 0 0 1 9 (42372794913113) false = box18909_6_gram13_left := by decide +kernel

private def box18909_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram13_run0 0 0 1 9 (42372794913113) true).map Grid.toRows)
private def box18909_6_gram13_right : Option (Grid 12) := box18909_6_gram13_rightRows.map Grid.ofRows
private theorem box18909_6_gram13_right_eq : splitChild? row18909Orientation.signs box18909_6_gram13_run0 0 0 1 9 (42372794913113) true = box18909_6_gram13_right := by decide +kernel

private def box18909_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram13_left.bind (run row18909Orientation.signs 32 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086baa8b65496219692a58695a1959853a891a691a971a2518541a195985364538143a9714380a195a9714051854186315496a195619561946453814354914391a971))).map Grid.toRows)
private def box18909_6_gram14_run0 : Option (Grid 12) := box18909_6_gram14_run0Rows.map Grid.ofRows
private theorem box18909_6_gram14_run0_eq : (box18909_6_gram13_left.bind (run row18909Orientation.signs 32 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086baa8b65496219692a58695a1959853a891a691a971a2518541a195985364538143a9714380a195a9714051854186315496a195619561946453814354914391a971)) = box18909_6_gram14_run0 := by decide +kernel

private def box18909_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram14_run0.bind (run row18909Orientation.signs 32 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086ba))).map Grid.toRows)
private def box18909_6_gram14_run32 : Option (Grid 12) := box18909_6_gram14_run32Rows.map Grid.ofRows
private theorem box18909_6_gram14_run32_eq : (box18909_6_gram14_run0.bind (run row18909Orientation.signs 32 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086ba)) = box18909_6_gram14_run32 := by decide +kernel

private def box18909_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram14_run32.bind (run row18909Orientation.signs 19 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b6))).map Grid.toRows)
private def box18909_6_gram14_run64 : Option (Grid 12) := box18909_6_gram14_run64Rows.map Grid.ofRows
private theorem box18909_6_gram14_run64_eq : (box18909_6_gram14_run32.bind (run row18909Orientation.signs 19 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b6)) = box18909_6_gram14_run64 := by decide +kernel

private theorem box18909_6_gram14_run : box18909_6_gram13_left.bind (run row18909Orientation.signs 83 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086baa8b65496219692a58695a1959853a891a691a971a2518541a195985364538143a9714380a195a9714051854186315496a195619561946453814354914391a971) = box18909_6_gram14_run64 :=
  run_from_eq row18909Orientation.signs 32 51 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086baa8b65496219692a58695a1959853a891a691a971a2518541a195985364538143a9714380a195a9714051854186315496a195619561946453814354914391a971 box18909_6_gram14_run0_eq (run_from_eq row18909Orientation.signs 32 19 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086ba box18909_6_gram14_run32_eq (box18909_6_gram14_run64_eq))

def box18909_6_gram14 : Tree 12 := .close 83 0x32868695639563859865859398628532653298a1925182312130321086ba85a981a9a6b8a8b68296219692a58695a195618498536532a891a691a97185412130321086baa8b65496219692a586956495a195619598536532a891a691a97185412130321086baa8b65496219692a58695a1959853a891a691a971a2518541a195985364538143a9714380a195a9714051854186315496a195619561946453814354914391a971
private theorem box18909_6_gram14_checked : box18909_6_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram14_run (by decide +kernel)

private def box18909_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram13_right.bind (run row18909Orientation.signs 4 0x9165619464535491))).map Grid.toRows)
private def box18909_6_gram15_run0 : Option (Grid 12) := box18909_6_gram15_run0Rows.map Grid.ofRows
private theorem box18909_6_gram15_run0_eq : (box18909_6_gram13_right.bind (run row18909Orientation.signs 4 0x9165619464535491)) = box18909_6_gram15_run0 := by decide +kernel

private theorem box18909_6_gram15_run : box18909_6_gram13_right.bind (run row18909Orientation.signs 4 0x9165619464535491) = box18909_6_gram15_run0 :=
  box18909_6_gram15_run0_eq

def box18909_6_gram15 : Tree 12 := .close 4 0x9165619464535491
private theorem box18909_6_gram15_checked : box18909_6_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram15_run (by decide +kernel)

def box18909_6_gram13 : Tree 12 := .split 9 0x639565326395615265326390a17575939051 1 9 (42372794913113) box18909_6_gram14 box18909_6_gram15
private theorem box18909_6_gram13_checked : box18909_6_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram13_run box18909_6_gram13_left_eq box18909_6_gram13_right_eq box18909_6_gram14_checked box18909_6_gram15_checked

def box18909_6_gram11 : Tree 12 := .split 1 0x8193 5 9 (34821941949790) box18909_6_gram12 box18909_6_gram13
private theorem box18909_6_gram11_checked : box18909_6_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram11_run box18909_6_gram11_left_eq box18909_6_gram11_right_eq box18909_6_gram12_checked box18909_6_gram13_checked

def box18909_6_gram7 : Tree 12 := .split 2 0x75914391 3 9 (-137564449657887) box18909_6_gram8 box18909_6_gram11
private theorem box18909_6_gram7_checked : box18909_6_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram7_run box18909_6_gram7_left_eq box18909_6_gram7_right_eq box18909_6_gram8_checked box18909_6_gram11_checked

private def box18909_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram6_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531))).map Grid.toRows)
private def box18909_6_gram16_run0 : Option (Grid 12) := box18909_6_gram16_run0Rows.map Grid.ofRows
private theorem box18909_6_gram16_run0_eq : (box18909_6_gram6_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531)) = box18909_6_gram16_run0 := by decide +kernel

private theorem box18909_6_gram16_run : box18909_6_gram6_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531) = box18909_6_gram16_run0 :=
  box18909_6_gram16_run0_eq

def box18909_6_gram16 : Tree 12 := .close 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531
private theorem box18909_6_gram16_checked : box18909_6_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram16_run (by decide +kernel)

def box18909_6_gram6 : Tree 12 := .split 1 0x4251 1 9 (64681481740248) box18909_6_gram7 box18909_6_gram16
private theorem box18909_6_gram6_checked : box18909_6_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram6_run box18909_6_gram6_left_eq box18909_6_gram6_right_eq box18909_6_gram7_checked box18909_6_gram16_checked

def box18909_6_gram2 : Tree 12 := .split 3 0x639791539531 5 9 (12264071242818) box18909_6_gram3 box18909_6_gram6
theorem box18909_6_gram2_checked : box18909_6_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram2_run box18909_6_gram2_left_eq box18909_6_gram2_right_eq box18909_6_gram3_checked box18909_6_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
