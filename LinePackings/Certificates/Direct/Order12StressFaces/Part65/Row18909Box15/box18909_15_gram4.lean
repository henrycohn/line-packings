module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram3_left.bind (run row18909Orientation.signs 26 0x98536453653254313210639561526532539143916390213032109153215360525391935190518541903150312130549153919351))).map Grid.toRows)
private def box18909_15_gram4_run0 : Option (Grid 12) := box18909_15_gram4_run0Rows.map Grid.ofRows
private theorem box18909_15_gram4_run0_eq : (box18909_15_gram3_left.bind (run row18909Orientation.signs 26 0x98536453653254313210639561526532539143916390213032109153215360525391935190518541903150312130549153919351)) = box18909_15_gram4_run0 := by decide +kernel

private theorem box18909_15_gram4_run : box18909_15_gram3_left.bind (run row18909Orientation.signs 26 0x98536453653254313210639561526532539143916390213032109153215360525391935190518541903150312130549153919351) = box18909_15_gram4_run0 :=
  box18909_15_gram4_run0_eq

private def box18909_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram4_run0 0 0 1 9 (51913459552841) false).map Grid.toRows)
private def box18909_15_gram4_left : Option (Grid 12) := box18909_15_gram4_leftRows.map Grid.ofRows
private theorem box18909_15_gram4_left_eq : splitChild? row18909Orientation.signs box18909_15_gram4_run0 0 0 1 9 (51913459552841) false = box18909_15_gram4_left := by decide +kernel

private def box18909_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram4_run0 0 0 1 9 (51913459552841) true).map Grid.toRows)
private def box18909_15_gram4_right : Option (Grid 12) := box18909_15_gram4_rightRows.map Grid.ofRows
private theorem box18909_15_gram4_right_eq : splitChild? row18909Orientation.signs box18909_15_gram4_run0 0 0 1 9 (51913459552841) true = box18909_15_gram4_right := by decide +kernel

private def box18909_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram4_left.bind (run row18909Orientation.signs 32 0xb598b2964296b986869563959865859492532153859140519865819465328591213032105496986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986521536532859121303210986521538143653253919351213032108695639553919351854182314380213032105496215381436532549153914391))).map Grid.toRows)
private def box18909_15_gram5_run0 : Option (Grid 12) := box18909_15_gram5_run0Rows.map Grid.ofRows
private theorem box18909_15_gram5_run0_eq : (box18909_15_gram4_left.bind (run row18909Orientation.signs 32 0xb598b2964296b986869563959865859492532153859140519865819465328591213032105496986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986521536532859121303210986521538143653253919351213032108695639553919351854182314380213032105496215381436532549153914391)) = box18909_15_gram5_run0 := by decide +kernel

private def box18909_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram5_run0.bind (run row18909Orientation.signs 32 0xb598b2964296b9868695639598658594925321538591405198658194653285912130321054969865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591))).map Grid.toRows)
private def box18909_15_gram5_run32 : Option (Grid 12) := box18909_15_gram5_run32Rows.map Grid.ofRows
private theorem box18909_15_gram5_run32_eq : (box18909_15_gram5_run0.bind (run row18909Orientation.signs 32 0xb598b2964296b9868695639598658594925321538591405198658194653285912130321054969865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591)) = box18909_15_gram5_run32 := by decide +kernel

private def box18909_15_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram5_run32.bind (run row18909Orientation.signs 27 0xb598b2964296b98686956395986585949253215385914051986581946532859121303210549698658194215365328591213032109865))).map Grid.toRows)
private def box18909_15_gram5_run64 : Option (Grid 12) := box18909_15_gram5_run64Rows.map Grid.ofRows
private theorem box18909_15_gram5_run64_eq : (box18909_15_gram5_run32.bind (run row18909Orientation.signs 27 0xb598b2964296b98686956395986585949253215385914051986581946532859121303210549698658194215365328591213032109865)) = box18909_15_gram5_run64 := by decide +kernel

private theorem box18909_15_gram5_run : box18909_15_gram4_left.bind (run row18909Orientation.signs 91 0xb598b2964296b986869563959865859492532153859140519865819465328591213032105496986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986521536532859121303210986521538143653253919351213032108695639553919351854182314380213032105496215381436532549153914391) = box18909_15_gram5_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0xb598b2964296b986869563959865859492532153859140519865819465328591213032105496986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986521536532859121303210986521538143653253919351213032108695639553919351854182314380213032105496215381436532549153914391 box18909_15_gram5_run0_eq (run_from_eq row18909Orientation.signs 32 27 0xb598b2964296b9868695639598658594925321538591405198658194653285912130321054969865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591 box18909_15_gram5_run32_eq (box18909_15_gram5_run64_eq))

private def box18909_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram5_run64 0 0 5 9 (12007998827458) false).map Grid.toRows)
private def box18909_15_gram5_left : Option (Grid 12) := box18909_15_gram5_leftRows.map Grid.ofRows
private theorem box18909_15_gram5_left_eq : splitChild? row18909Orientation.signs box18909_15_gram5_run64 0 0 5 9 (12007998827458) false = box18909_15_gram5_left := by decide +kernel

private def box18909_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram5_run64 0 0 5 9 (12007998827458) true).map Grid.toRows)
private def box18909_15_gram5_right : Option (Grid 12) := box18909_15_gram5_rightRows.map Grid.ofRows
private theorem box18909_15_gram5_right_eq : splitChild? row18909Orientation.signs box18909_15_gram5_run64 0 0 5 9 (12007998827458) true = box18909_15_gram5_right := by decide +kernel

private def box18909_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram5_left.bind (run row18909Orientation.signs 32 0x50425432549153914351405150314321428082402130321082b65496b29642962196869561959865b26585946194659392636453925342539153b56265328591549153919351438021303210))).map Grid.toRows)
private def box18909_15_gram6_run0 : Option (Grid 12) := box18909_15_gram6_run0Rows.map Grid.ofRows
private theorem box18909_15_gram6_run0_eq : (box18909_15_gram5_left.bind (run row18909Orientation.signs 32 0x50425432549153914351405150314321428082402130321082b65496b29642962196869561959865b26585946194659392636453925342539153b56265328591549153919351438021303210)) = box18909_15_gram6_run0 := by decide +kernel

private def box18909_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram6_run0.bind (run row18909Orientation.signs 6 0x504254325491539143514051))).map Grid.toRows)
private def box18909_15_gram6_run32 : Option (Grid 12) := box18909_15_gram6_run32Rows.map Grid.ofRows
private theorem box18909_15_gram6_run32_eq : (box18909_15_gram6_run0.bind (run row18909Orientation.signs 6 0x504254325491539143514051)) = box18909_15_gram6_run32 := by decide +kernel

private theorem box18909_15_gram6_run : box18909_15_gram5_left.bind (run row18909Orientation.signs 38 0x50425432549153914351405150314321428082402130321082b65496b29642962196869561959865b26585946194659392636453925342539153b56265328591549153919351438021303210) = box18909_15_gram6_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x50425432549153914351405150314321428082402130321082b65496b29642962196869561959865b26585946194659392636453925342539153b56265328591549153919351438021303210 box18909_15_gram6_run0_eq (box18909_15_gram6_run32_eq)

def box18909_15_gram6 : Tree 12 := .close 38 0x50425432549153914351405150314321428082402130321082b65496b29642962196869561959865b26585946194659392636453925342539153b56265328591549153919351438021303210
private theorem box18909_15_gram6_checked : box18909_15_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram6_run (by decide +kernel)

private def box18909_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram5_right.bind (run row18909Orientation.signs 30 0xb163b362b265b591b198b9868695986585948194b183b163b36285919865b265859140514380b598b98686956395619598658594b562859154966495))).map Grid.toRows)
private def box18909_15_gram7_run0 : Option (Grid 12) := box18909_15_gram7_run0Rows.map Grid.ofRows
private theorem box18909_15_gram7_run0_eq : (box18909_15_gram5_right.bind (run row18909Orientation.signs 30 0xb163b362b265b591b198b9868695986585948194b183b163b36285919865b265859140514380b598b98686956395619598658594b562859154966495)) = box18909_15_gram7_run0 := by decide +kernel

private theorem box18909_15_gram7_run : box18909_15_gram5_right.bind (run row18909Orientation.signs 30 0xb163b362b265b591b198b9868695986585948194b183b163b36285919865b265859140514380b598b98686956395619598658594b562859154966495) = box18909_15_gram7_run0 :=
  box18909_15_gram7_run0_eq

private def box18909_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram7_run0 0 0 3 9 (-117300273263824) false).map Grid.toRows)
private def box18909_15_gram7_left : Option (Grid 12) := box18909_15_gram7_leftRows.map Grid.ofRows
private theorem box18909_15_gram7_left_eq : splitChild? row18909Orientation.signs box18909_15_gram7_run0 0 0 3 9 (-117300273263824) false = box18909_15_gram7_left := by decide +kernel

private def box18909_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram7_run0 0 0 3 9 (-117300273263824) true).map Grid.toRows)
private def box18909_15_gram7_right : Option (Grid 12) := box18909_15_gram7_rightRows.map Grid.ofRows
private theorem box18909_15_gram7_right_eq : splitChild? row18909Orientation.signs box18909_15_gram7_run0 0 0 3 9 (-117300273263824) true = box18909_15_gram7_right := by decide +kernel

private def box18909_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram7_left.bind (run row18909Orientation.signs 22 0x852082b6b2968695b265b583b562b362853265328531503182403240639782b6429692534253b39153914391))).map Grid.toRows)
private def box18909_15_gram8_run0 : Option (Grid 12) := box18909_15_gram8_run0Rows.map Grid.ofRows
private theorem box18909_15_gram8_run0_eq : (box18909_15_gram7_left.bind (run row18909Orientation.signs 22 0x852082b6b2968695b265b583b562b362853265328531503182403240639782b6429692534253b39153914391)) = box18909_15_gram8_run0 := by decide +kernel

private theorem box18909_15_gram8_run : box18909_15_gram7_left.bind (run row18909Orientation.signs 22 0x852082b6b2968695b265b583b562b362853265328531503182403240639782b6429692534253b39153914391) = box18909_15_gram8_run0 :=
  box18909_15_gram8_run0_eq

def box18909_15_gram8 : Tree 12 := .close 22 0x852082b6b2968695b265b583b562b362853265328531503182403240639782b6429692534253b39153914391
private theorem box18909_15_gram8_checked : box18909_15_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram8_run (by decide +kernel)

private def box18909_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram7_right.bind (run row18909Orientation.signs 32 0x852082b6805285918520b29882b6b296b986819598659263985386539253853265328591b29150318240324021303210b19882b6b2964296b986869563959865b265859492639253425321536532b5915391))).map Grid.toRows)
private def box18909_15_gram9_run0 : Option (Grid 12) := box18909_15_gram9_run0Rows.map Grid.ofRows
private theorem box18909_15_gram9_run0_eq : (box18909_15_gram7_right.bind (run row18909Orientation.signs 32 0x852082b6805285918520b29882b6b296b986819598659263985386539253853265328591b29150318240324021303210b19882b6b2964296b986869563959865b265859492639253425321536532b5915391)) = box18909_15_gram9_run0 := by decide +kernel

private def box18909_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram9_run0.bind (run row18909Orientation.signs 9 0x852082b6805285918520b29882b6b296b986))).map Grid.toRows)
private def box18909_15_gram9_run32 : Option (Grid 12) := box18909_15_gram9_run32Rows.map Grid.ofRows
private theorem box18909_15_gram9_run32_eq : (box18909_15_gram9_run0.bind (run row18909Orientation.signs 9 0x852082b6805285918520b29882b6b296b986)) = box18909_15_gram9_run32 := by decide +kernel

private theorem box18909_15_gram9_run : box18909_15_gram7_right.bind (run row18909Orientation.signs 41 0x852082b6805285918520b29882b6b296b986819598659263985386539253853265328591b29150318240324021303210b19882b6b2964296b986869563959865b265859492639253425321536532b5915391) = box18909_15_gram9_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x852082b6805285918520b29882b6b296b986819598659263985386539253853265328591b29150318240324021303210b19882b6b2964296b986869563959865b265859492639253425321536532b5915391 box18909_15_gram9_run0_eq (box18909_15_gram9_run32_eq)

def box18909_15_gram9 : Tree 12 := .close 41 0x852082b6805285918520b29882b6b296b986819598659263985386539253853265328591b29150318240324021303210b19882b6b2964296b986869563959865b265859492639253425321536532b5915391
private theorem box18909_15_gram9_checked : box18909_15_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram9_run (by decide +kernel)

def box18909_15_gram7 : Tree 12 := .split 30 0xb163b362b265b591b198b9868695986585948194b183b163b36285919865b265859140514380b598b98686956395619598658594b562859154966495 3 9 (-117300273263824) box18909_15_gram8 box18909_15_gram9
private theorem box18909_15_gram7_checked : box18909_15_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram7_run box18909_15_gram7_left_eq box18909_15_gram7_right_eq box18909_15_gram8_checked box18909_15_gram9_checked

def box18909_15_gram5 : Tree 12 := .split 91 0xb598b2964296b986869563959865859492532153859140519865819465328591213032105496986581942153653285912130321098658194215365328591213032109865819421536532859121303210986581942153653285912130321098658194215365328591213032109865819421536532859121303210986521536532859121303210986521538143653253919351213032108695639553919351854182314380213032105496215381436532549153914391 5 9 (12007998827458) box18909_15_gram6 box18909_15_gram7
private theorem box18909_15_gram5_checked : box18909_15_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram5_run box18909_15_gram5_left_eq box18909_15_gram5_right_eq box18909_15_gram6_checked box18909_15_gram7_checked

private def box18909_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram4_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram10_run0 : Option (Grid 12) := box18909_15_gram10_run0Rows.map Grid.ofRows
private theorem box18909_15_gram10_run0_eq : (box18909_15_gram4_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram10_run0 := by decide +kernel

private theorem box18909_15_gram10_run : box18909_15_gram4_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram10_run0 :=
  box18909_15_gram10_run0_eq

def box18909_15_gram10 : Tree 12 := .close 1 0x9531
private theorem box18909_15_gram10_checked : box18909_15_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram10_run (by decide +kernel)

def box18909_15_gram4 : Tree 12 := .split 26 0x98536453653254313210639561526532539143916390213032109153215360525391935190518541903150312130549153919351 1 9 (51913459552841) box18909_15_gram5 box18909_15_gram10
theorem box18909_15_gram4_checked : box18909_15_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram4_run box18909_15_gram4_left_eq box18909_15_gram4_right_eq box18909_15_gram5_checked box18909_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
