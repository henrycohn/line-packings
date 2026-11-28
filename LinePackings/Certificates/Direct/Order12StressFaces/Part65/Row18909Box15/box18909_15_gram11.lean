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
private theorem box18909_15_gram11_run : box18909_15_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram3_right

private def box18909_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram3_right 0 0 3 9 (-138572547640748) false).map Grid.toRows)
private def box18909_15_gram11_left : Option (Grid 12) := box18909_15_gram11_leftRows.map Grid.ofRows
private theorem box18909_15_gram11_left_eq : splitChild? row18909Orientation.signs box18909_15_gram3_right 0 0 3 9 (-138572547640748) false = box18909_15_gram11_left := by decide +kernel

private def box18909_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram3_right 0 0 3 9 (-138572547640748) true).map Grid.toRows)
private def box18909_15_gram11_right : Option (Grid 12) := box18909_15_gram11_rightRows.map Grid.ofRows
private theorem box18909_15_gram11_right_eq : splitChild? row18909Orientation.signs box18909_15_gram3_right 0 0 3 9 (-138572547640748) true = box18909_15_gram11_right := by decide +kernel

private def box18909_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram11_left.bind (run row18909Orientation.signs 11 0x90434380403143804083439180319130819390839051))).map Grid.toRows)
private def box18909_15_gram12_run0 : Option (Grid 12) := box18909_15_gram12_run0Rows.map Grid.ofRows
private theorem box18909_15_gram12_run0_eq : (box18909_15_gram11_left.bind (run row18909Orientation.signs 11 0x90434380403143804083439180319130819390839051)) = box18909_15_gram12_run0 := by decide +kernel

private theorem box18909_15_gram12_run : box18909_15_gram11_left.bind (run row18909Orientation.signs 11 0x90434380403143804083439180319130819390839051) = box18909_15_gram12_run0 :=
  box18909_15_gram12_run0_eq

def box18909_15_gram12 : Tree 12 := .close 11 0x90434380403143804083439180319130819390839051
private theorem box18909_15_gram12_checked : box18909_15_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram12_run (by decide +kernel)

private theorem box18909_15_gram13_run : box18909_15_gram11_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram11_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram11_right

private def box18909_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram11_right 0 0 1 9 (52213555025461) false).map Grid.toRows)
private def box18909_15_gram13_left : Option (Grid 12) := box18909_15_gram13_leftRows.map Grid.ofRows
private theorem box18909_15_gram13_left_eq : splitChild? row18909Orientation.signs box18909_15_gram11_right 0 0 1 9 (52213555025461) false = box18909_15_gram13_left := by decide +kernel

private def box18909_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram11_right 0 0 1 9 (52213555025461) true).map Grid.toRows)
private def box18909_15_gram13_right : Option (Grid 12) := box18909_15_gram13_rightRows.map Grid.ofRows
private theorem box18909_15_gram13_right_eq : splitChild? row18909Orientation.signs box18909_15_gram11_right 0 0 1 9 (52213555025461) true = box18909_15_gram13_right := by decide +kernel

private def box18909_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram13_left.bind (run row18909Orientation.signs 11 0x72637691769363956152653263956532639061949051))).map Grid.toRows)
private def box18909_15_gram14_run0 : Option (Grid 12) := box18909_15_gram14_run0Rows.map Grid.ofRows
private theorem box18909_15_gram14_run0_eq : (box18909_15_gram13_left.bind (run row18909Orientation.signs 11 0x72637691769363956152653263956532639061949051)) = box18909_15_gram14_run0 := by decide +kernel

private theorem box18909_15_gram14_run : box18909_15_gram13_left.bind (run row18909Orientation.signs 11 0x72637691769363956152653263956532639061949051) = box18909_15_gram14_run0 :=
  box18909_15_gram14_run0_eq

private def box18909_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram14_run0 0 0 5 9 (52459105249102) false).map Grid.toRows)
private def box18909_15_gram14_left : Option (Grid 12) := box18909_15_gram14_leftRows.map Grid.ofRows
private theorem box18909_15_gram14_left_eq : splitChild? row18909Orientation.signs box18909_15_gram14_run0 0 0 5 9 (52459105249102) false = box18909_15_gram14_left := by decide +kernel

private def box18909_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram14_run0 0 0 5 9 (52459105249102) true).map Grid.toRows)
private def box18909_15_gram14_right : Option (Grid 12) := box18909_15_gram14_rightRows.map Grid.ofRows
private theorem box18909_15_gram14_right_eq : splitChild? row18909Orientation.signs box18909_15_gram14_run0 0 0 5 9 (52459105249102) true = box18909_15_gram14_right := by decide +kernel

private def box18909_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram14_left.bind (run row18909Orientation.signs 15 0x215343802130321063952153405150312130321021536532759154915391))).map Grid.toRows)
private def box18909_15_gram15_run0 : Option (Grid 12) := box18909_15_gram15_run0Rows.map Grid.ofRows
private theorem box18909_15_gram15_run0_eq : (box18909_15_gram14_left.bind (run row18909Orientation.signs 15 0x215343802130321063952153405150312130321021536532759154915391)) = box18909_15_gram15_run0 := by decide +kernel

private theorem box18909_15_gram15_run : box18909_15_gram14_left.bind (run row18909Orientation.signs 15 0x215343802130321063952153405150312130321021536532759154915391) = box18909_15_gram15_run0 :=
  box18909_15_gram15_run0_eq

private def box18909_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram15_run0 0 0 3 9 (-120479299714482) false).map Grid.toRows)
private def box18909_15_gram15_left : Option (Grid 12) := box18909_15_gram15_leftRows.map Grid.ofRows
private theorem box18909_15_gram15_left_eq : splitChild? row18909Orientation.signs box18909_15_gram15_run0 0 0 3 9 (-120479299714482) false = box18909_15_gram15_left := by decide +kernel

private def box18909_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram15_run0 0 0 3 9 (-120479299714482) true).map Grid.toRows)
private def box18909_15_gram15_right : Option (Grid 12) := box18909_15_gram15_rightRows.map Grid.ofRows
private theorem box18909_15_gram15_right_eq : splitChild? row18909Orientation.signs box18909_15_gram15_run0 0 0 3 9 (-120479299714482) true = box18909_15_gram15_right := by decide +kernel

private def box18909_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram15_left.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b3626532859140514380324054964296649563956195b265a0939263985392534253b56265328591a0514051543150313210a397639742966395a975759364937093215381436532539143919831903121303210))).map Grid.toRows)
private def box18909_15_gram16_run0 : Option (Grid 12) := box18909_15_gram16_run0Rows.map Grid.ofRows
private theorem box18909_15_gram16_run0_eq : (box18909_15_gram15_left.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b3626532859140514380324054964296649563956195b265a0939263985392534253b56265328591a0514051543150313210a397639742966395a975759364937093215381436532539143919831903121303210)) = box18909_15_gram16_run0 := by decide +kernel

private def box18909_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram16_run0.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b362653285914051438032405496429664956395))).map Grid.toRows)
private def box18909_15_gram16_run32 : Option (Grid 12) := box18909_15_gram16_run32Rows.map Grid.ofRows
private theorem box18909_15_gram16_run32_eq : (box18909_15_gram16_run0.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b362653285914051438032405496429664956395)) = box18909_15_gram16_run32 := by decide +kernel

private def box18909_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram16_run32.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391))).map Grid.toRows)
private def box18909_15_gram16_run64 : Option (Grid 12) := box18909_15_gram16_run64Rows.map Grid.ofRows
private theorem box18909_15_gram16_run64_eq : (box18909_15_gram16_run32.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391)) = box18909_15_gram16_run64 := by decide +kernel

private def box18909_15_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram16_run64.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071))).map Grid.toRows)
private def box18909_15_gram16_run96 : Option (Grid 12) := box18909_15_gram16_run96Rows.map Grid.ofRows
private theorem box18909_15_gram16_run96_eq : (box18909_15_gram16_run64.bind (run row18909Orientation.signs 32 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071)) = box18909_15_gram16_run96 := by decide +kernel

private def box18909_15_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram16_run96.bind (run row18909Orientation.signs 23 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b791))).map Grid.toRows)
private def box18909_15_gram16_run128 : Option (Grid 12) := box18909_15_gram16_run128Rows.map Grid.ofRows
private theorem box18909_15_gram16_run128_eq : (box18909_15_gram16_run96.bind (run row18909Orientation.signs 23 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b791)) = box18909_15_gram16_run128 := by decide +kernel

private theorem box18909_15_gram16_run : box18909_15_gram15_left.bind (run row18909Orientation.signs 151 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b3626532859140514380324054964296649563956195b265a0939263985392534253b56265328591a0514051543150313210a397639742966395a975759364937093215381436532539143919831903121303210) = box18909_15_gram16_run128 :=
  run_from_eq row18909Orientation.signs 32 119 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b3626532859140514380324054964296649563956195b265a0939263985392534253b56265328591a0514051543150313210a397639742966395a975759364937093215381436532539143919831903121303210 box18909_15_gram16_run0_eq (run_from_eq row18909Orientation.signs 32 87 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b362653285914051438032405496429664956395 box18909_15_gram16_run32_eq (run_from_eq row18909Orientation.signs 32 55 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391 box18909_15_gram16_run64_eq (run_from_eq row18909Orientation.signs 32 23 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071 box18909_15_gram16_run96_eq (box18909_15_gram16_run128_eq))))

def box18909_15_gram16 : Tree 12 := .close 151 0xa970a93070baa0b8b09893a7a397a895a975a365a065756398539053508280529842b0426532a9b1a6b1b7a1b79185917591b980b480428032408520b198b09882b67695a1958195a975b965b065b193b583b483756371638653825342536043b562b362b062805260526532a071b9614051428032408520b498b29882b654964296869576956395a1956195a975b265b58375639263b163716398539253825342536043b562b36265328591b391b291a67140518541438032402130b19854964296b98686957695649563958594b1839263b163985392534253b3626532859140514380324054964296649563956195b265a0939263985392534253b56265328591a0514051543150313210a397639742966395a975759364937093215381436532539143919831903121303210
private theorem box18909_15_gram16_checked : box18909_15_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram16_run (by decide +kernel)

private def box18909_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram15_right.bind (run row18909Orientation.signs 26 0xa1952153a97121303210a195a97121303210a1952153a9713210a195a971a195a971a1956493a9716395a195a975759371935391))).map Grid.toRows)
private def box18909_15_gram17_run0 : Option (Grid 12) := box18909_15_gram17_run0Rows.map Grid.ofRows
private theorem box18909_15_gram17_run0_eq : (box18909_15_gram15_right.bind (run row18909Orientation.signs 26 0xa1952153a97121303210a195a97121303210a1952153a9713210a195a971a195a971a1956493a9716395a195a975759371935391)) = box18909_15_gram17_run0 := by decide +kernel

private theorem box18909_15_gram17_run : box18909_15_gram15_right.bind (run row18909Orientation.signs 26 0xa1952153a97121303210a195a97121303210a1952153a9713210a195a971a195a971a1956493a9716395a195a975759371935391) = box18909_15_gram17_run0 :=
  box18909_15_gram17_run0_eq

private def box18909_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram17_run0 0 0 1 9 (41044963489531) false).map Grid.toRows)
private def box18909_15_gram17_left : Option (Grid 12) := box18909_15_gram17_leftRows.map Grid.ofRows
private theorem box18909_15_gram17_left_eq : splitChild? row18909Orientation.signs box18909_15_gram17_run0 0 0 1 9 (41044963489531) false = box18909_15_gram17_left := by decide +kernel

private def box18909_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram17_run0 0 0 1 9 (41044963489531) true).map Grid.toRows)
private def box18909_15_gram17_right : Option (Grid 12) := box18909_15_gram17_rightRows.map Grid.ofRows
private theorem box18909_15_gram17_right_eq : splitChild? row18909Orientation.signs box18909_15_gram17_run0 0 0 1 9 (41044963489531) true = box18909_15_gram17_right := by decide +kernel

private def box18909_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram17_left.bind (run row18909Orientation.signs 32 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a9719251438032402130321042966495a195619598539253425321536532a9719251405198418541213032104296a19561947193925321538143549153914391a97121303210))).map Grid.toRows)
private def box18909_15_gram18_run0 : Option (Grid 12) := box18909_15_gram18_run0Rows.map Grid.ofRows
private theorem box18909_15_gram18_run0_eq : (box18909_15_gram17_left.bind (run row18909Orientation.signs 32 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a9719251438032402130321042966495a195619598539253425321536532a9719251405198418541213032104296a19561947193925321538143549153914391a97121303210)) = box18909_15_gram18_run0 := by decide +kernel

private def box18909_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram18_run0.bind (run row18909Orientation.signs 32 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a97192514380))).map Grid.toRows)
private def box18909_15_gram18_run32 : Option (Grid 12) := box18909_15_gram18_run32Rows.map Grid.ofRows
private theorem box18909_15_gram18_run32_eq : (box18909_15_gram18_run0.bind (run row18909Orientation.signs 32 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a97192514380)) = box18909_15_gram18_run32 := by decide +kernel

private def box18909_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram18_run32.bind (run row18909Orientation.signs 17 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395))).map Grid.toRows)
private def box18909_15_gram18_run64 : Option (Grid 12) := box18909_15_gram18_run64Rows.map Grid.ofRows
private theorem box18909_15_gram18_run64_eq : (box18909_15_gram18_run32.bind (run row18909Orientation.signs 17 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395)) = box18909_15_gram18_run64 := by decide +kernel

private theorem box18909_15_gram18_run : box18909_15_gram17_left.bind (run row18909Orientation.signs 81 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a9719251438032402130321042966495a195619598539253425321536532a9719251405198418541213032104296a19561947193925321538143549153914391a97121303210) = box18909_15_gram18_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a9719251438032402130321042966495a195619598539253425321536532a9719251405198418541213032104296a19561947193925321538143549153914391a97121303210 box18909_15_gram18_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a97192514380 box18909_15_gram18_run32_eq (box18909_15_gram18_run64_eq))

def box18909_15_gram18 : Tree 12 := .close 81 0x8563653285919861324086ba61ba85a9a6b8b198a8b64296b986a895869564956395b195a1959865925342536532a6918591a9719251984185413240213086baa8b6429686956495a195619598539253425381436532a891a6918591a9719251438032402130321042966495a195619598539253425321536532a9719251405198418541213032104296a19561947193925321538143549153914391a97121303210
private theorem box18909_15_gram18_checked : box18909_15_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram18_run (by decide +kernel)

private def box18909_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram17_right.bind (run row18909Orientation.signs 8 0x92619251213032102196619561949253))).map Grid.toRows)
private def box18909_15_gram19_run0 : Option (Grid 12) := box18909_15_gram19_run0Rows.map Grid.ofRows
private theorem box18909_15_gram19_run0_eq : (box18909_15_gram17_right.bind (run row18909Orientation.signs 8 0x92619251213032102196619561949253)) = box18909_15_gram19_run0 := by decide +kernel

private theorem box18909_15_gram19_run : box18909_15_gram17_right.bind (run row18909Orientation.signs 8 0x92619251213032102196619561949253) = box18909_15_gram19_run0 :=
  box18909_15_gram19_run0_eq

def box18909_15_gram19 : Tree 12 := .close 8 0x92619251213032102196619561949253
private theorem box18909_15_gram19_checked : box18909_15_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram19_run (by decide +kernel)

def box18909_15_gram17 : Tree 12 := .split 26 0xa1952153a97121303210a195a97121303210a1952153a9713210a195a971a195a971a1956493a9716395a195a975759371935391 1 9 (41044963489531) box18909_15_gram18 box18909_15_gram19
private theorem box18909_15_gram17_checked : box18909_15_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram17_run box18909_15_gram17_left_eq box18909_15_gram17_right_eq box18909_15_gram18_checked box18909_15_gram19_checked

def box18909_15_gram15 : Tree 12 := .split 15 0x215343802130321063952153405150312130321021536532759154915391 3 9 (-120479299714482) box18909_15_gram16 box18909_15_gram17
private theorem box18909_15_gram15_checked : box18909_15_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram15_run box18909_15_gram15_left_eq box18909_15_gram15_right_eq box18909_15_gram16_checked box18909_15_gram17_checked

private def box18909_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram14_right.bind (run row18909Orientation.signs 2 0x43807591))).map Grid.toRows)
private def box18909_15_gram20_run0 : Option (Grid 12) := box18909_15_gram20_run0Rows.map Grid.ofRows
private theorem box18909_15_gram20_run0_eq : (box18909_15_gram14_right.bind (run row18909Orientation.signs 2 0x43807591)) = box18909_15_gram20_run0 := by decide +kernel

private theorem box18909_15_gram20_run : box18909_15_gram14_right.bind (run row18909Orientation.signs 2 0x43807591) = box18909_15_gram20_run0 :=
  box18909_15_gram20_run0_eq

private def box18909_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram20_run0 0 0 3 9 (-120479299714482) false).map Grid.toRows)
private def box18909_15_gram20_left : Option (Grid 12) := box18909_15_gram20_leftRows.map Grid.ofRows
private theorem box18909_15_gram20_left_eq : splitChild? row18909Orientation.signs box18909_15_gram20_run0 0 0 3 9 (-120479299714482) false = box18909_15_gram20_left := by decide +kernel

private def box18909_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram20_run0 0 0 3 9 (-120479299714482) true).map Grid.toRows)
private def box18909_15_gram20_right : Option (Grid 12) := box18909_15_gram20_rightRows.map Grid.ofRows
private theorem box18909_15_gram20_right_eq : splitChild? row18909Orientation.signs box18909_15_gram20_run0 0 0 3 9 (-120479299714482) true = box18909_15_gram20_right := by decide +kernel

private def box18909_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram20_left.bind (run row18909Orientation.signs 12 0x6395a195653272916397a975759392532153814353914391))).map Grid.toRows)
private def box18909_15_gram21_run0 : Option (Grid 12) := box18909_15_gram21_run0Rows.map Grid.ofRows
private theorem box18909_15_gram21_run0_eq : (box18909_15_gram20_left.bind (run row18909Orientation.signs 12 0x6395a195653272916397a975759392532153814353914391)) = box18909_15_gram21_run0 := by decide +kernel

private theorem box18909_15_gram21_run : box18909_15_gram20_left.bind (run row18909Orientation.signs 12 0x6395a195653272916397a975759392532153814353914391) = box18909_15_gram21_run0 :=
  box18909_15_gram21_run0_eq

private def box18909_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram21_run0 0 0 1 9 (41044963489531) false).map Grid.toRows)
private def box18909_15_gram21_left : Option (Grid 12) := box18909_15_gram21_leftRows.map Grid.ofRows
private theorem box18909_15_gram21_left_eq : splitChild? row18909Orientation.signs box18909_15_gram21_run0 0 0 1 9 (41044963489531) false = box18909_15_gram21_left := by decide +kernel

private def box18909_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram21_run0 0 0 1 9 (41044963489531) true).map Grid.toRows)
private def box18909_15_gram21_right : Option (Grid 12) := box18909_15_gram21_rightRows.map Grid.ofRows
private theorem box18909_15_gram21_right_eq : splitChild? row18909Orientation.signs box18909_15_gram21_run0 0 0 1 9 (41044963489531) true = box18909_15_gram21_right := by decide +kernel

private def box18909_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram21_left.bind (run row18909Orientation.signs 32 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691a971b271a271b961b76121303210b198b98672a586956395b195a19561957293719321538543814365328591549153914391a291a97192519841983121303210))).map Grid.toRows)
private def box18909_15_gram22_run0 : Option (Grid 12) := box18909_15_gram22_run0Rows.map Grid.ofRows
private theorem box18909_15_gram22_run0_eq : (box18909_15_gram21_left.bind (run row18909Orientation.signs 32 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691a971b271a271b961b76121303210b198b98672a586956395b195a19561957293719321538543814365328591549153914391a291a97192519841983121303210)) = box18909_15_gram22_run0 := by decide +kernel

private def box18909_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram22_run0.bind (run row18909Orientation.signs 12 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691))).map Grid.toRows)
private def box18909_15_gram22_run32 : Option (Grid 12) := box18909_15_gram22_run32Rows.map Grid.ofRows
private theorem box18909_15_gram22_run32_eq : (box18909_15_gram22_run0.bind (run row18909Orientation.signs 12 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691)) = box18909_15_gram22_run32 := by decide +kernel

private theorem box18909_15_gram22_run : box18909_15_gram21_left.bind (run row18909Orientation.signs 44 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691a971b271a271b961b76121303210b198b98672a586956395b195a19561957293719321538543814365328591549153914391a291a97192519841983121303210) = box18909_15_gram22_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691a971b271a271b961b76121303210b198b98672a586956395b195a19561957293719321538543814365328591549153914391a291a97192519841983121303210 box18909_15_gram22_run0_eq (box18909_15_gram22_run32_eq)

def box18909_15_gram22 : Tree 12 := .close 44 0xa1b6b196a1956195b1726532a6b1b9a1b7a172a1b791a691a971b271a271b961b76121303210b198b98672a586956395b195a19561957293719321538543814365328591549153914391a291a97192519841983121303210
private theorem box18909_15_gram22_checked : box18909_15_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram22_run (by decide +kernel)

private def box18909_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram21_right.bind (run row18909Orientation.signs 32 0xb098b0626052653265916391b2916071b96198315031b198b98686957695b19561956194719370936453925381436532859175915491539143919051983190313210))).map Grid.toRows)
private def box18909_15_gram23_run0 : Option (Grid 12) := box18909_15_gram23_run0Rows.map Grid.ofRows
private theorem box18909_15_gram23_run0_eq : (box18909_15_gram21_right.bind (run row18909Orientation.signs 32 0xb098b0626052653265916391b2916071b96198315031b198b98686957695b19561956194719370936453925381436532859175915491539143919051983190313210)) = box18909_15_gram23_run0 := by decide +kernel

private def box18909_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram23_run0.bind (run row18909Orientation.signs 1 0xb098))).map Grid.toRows)
private def box18909_15_gram23_run32 : Option (Grid 12) := box18909_15_gram23_run32Rows.map Grid.ofRows
private theorem box18909_15_gram23_run32_eq : (box18909_15_gram23_run0.bind (run row18909Orientation.signs 1 0xb098)) = box18909_15_gram23_run32 := by decide +kernel

private theorem box18909_15_gram23_run : box18909_15_gram21_right.bind (run row18909Orientation.signs 33 0xb098b0626052653265916391b2916071b96198315031b198b98686957695b19561956194719370936453925381436532859175915491539143919051983190313210) = box18909_15_gram23_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xb098b0626052653265916391b2916071b96198315031b198b98686957695b19561956194719370936453925381436532859175915491539143919051983190313210 box18909_15_gram23_run0_eq (box18909_15_gram23_run32_eq)

def box18909_15_gram23 : Tree 12 := .close 33 0xb098b0626052653265916391b2916071b96198315031b198b98686957695b19561956194719370936453925381436532859175915491539143919051983190313210
private theorem box18909_15_gram23_checked : box18909_15_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram23_run (by decide +kernel)

def box18909_15_gram21 : Tree 12 := .split 12 0x6395a195653272916397a975759392532153814353914391 1 9 (41044963489531) box18909_15_gram22 box18909_15_gram23
private theorem box18909_15_gram21_checked : box18909_15_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram21_run box18909_15_gram21_left_eq box18909_15_gram21_right_eq box18909_15_gram22_checked box18909_15_gram23_checked

private def box18909_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram20_right.bind (run row18909Orientation.signs 11 0x6395a195a971a195a971a195a971a195a97575937193))).map Grid.toRows)
private def box18909_15_gram24_run0 : Option (Grid 12) := box18909_15_gram24_run0Rows.map Grid.ofRows
private theorem box18909_15_gram24_run0_eq : (box18909_15_gram20_right.bind (run row18909Orientation.signs 11 0x6395a195a971a195a971a195a971a195a97575937193)) = box18909_15_gram24_run0 := by decide +kernel

private theorem box18909_15_gram24_run : box18909_15_gram20_right.bind (run row18909Orientation.signs 11 0x6395a195a971a195a971a195a971a195a97575937193) = box18909_15_gram24_run0 :=
  box18909_15_gram24_run0_eq

private def box18909_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram24_run0 0 0 1 9 (41044963489531) false).map Grid.toRows)
private def box18909_15_gram24_left : Option (Grid 12) := box18909_15_gram24_leftRows.map Grid.ofRows
private theorem box18909_15_gram24_left_eq : splitChild? row18909Orientation.signs box18909_15_gram24_run0 0 0 1 9 (41044963489531) false = box18909_15_gram24_left := by decide +kernel

private def box18909_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram24_run0 0 0 1 9 (41044963489531) true).map Grid.toRows)
private def box18909_15_gram24_right : Option (Grid 12) := box18909_15_gram24_rightRows.map Grid.ofRows
private theorem box18909_15_gram24_right_eq : splitChild? row18909Orientation.signs box18909_15_gram24_run0 0 0 1 9 (41044963489531) true = box18909_15_gram24_right := by decide +kernel

private def box18909_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram24_left.bind (run row18909Orientation.signs 32 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691a9712130321086baa8b692a58695a195619521956532a891a691a97192519841854198312130321092a5a19561957193215381436532549153914391a971a251))).map Grid.toRows)
private def box18909_15_gram25_run0 : Option (Grid 12) := box18909_15_gram25_run0Rows.map Grid.ofRows
private theorem box18909_15_gram25_run0_eq : (box18909_15_gram24_left.bind (run row18909Orientation.signs 32 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691a9712130321086baa8b692a58695a195619521956532a891a691a97192519841854198312130321092a5a19561957193215381436532549153914391a971a251)) = box18909_15_gram25_run0 := by decide +kernel

private def box18909_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram25_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691))).map Grid.toRows)
private def box18909_15_gram25_run32 : Option (Grid 12) := box18909_15_gram25_run32Rows.map Grid.ofRows
private theorem box18909_15_gram25_run32_eq : (box18909_15_gram25_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691)) = box18909_15_gram25_run32 := by decide +kernel

private def box18909_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram25_run32.bind (run row18909Orientation.signs 7 0x61baa6b8b1986198a8b6b986b1a5))).map Grid.toRows)
private def box18909_15_gram25_run64 : Option (Grid 12) := box18909_15_gram25_run64Rows.map Grid.ofRows
private theorem box18909_15_gram25_run64_eq : (box18909_15_gram25_run32.bind (run row18909Orientation.signs 7 0x61baa6b8b1986198a8b6b986b1a5)) = box18909_15_gram25_run64 := by decide +kernel

private theorem box18909_15_gram25_run : box18909_15_gram24_left.bind (run row18909Orientation.signs 71 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691a9712130321086baa8b692a58695a195619521956532a891a691a97192519841854198312130321092a5a19561957193215381436532549153914391a971a251) = box18909_15_gram25_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691a9712130321086baa8b692a58695a195619521956532a891a691a97192519841854198312130321092a5a19561957193215381436532549153914391a971a251 box18909_15_gram25_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691 box18909_15_gram25_run32_eq (box18909_15_gram25_run64_eq))

def box18909_15_gram25 : Tree 12 := .close 71 0x61baa6b8b1986198a8b6b986b1a5869598656532321086baa6b85397a8b6b5a6869521959865653275a1a891a691a9712130321086ba5397a8b692a58695b195a19561952195653275a1a891a691a9712130321086baa8b692a58695a195619521956532a891a691a97192519841854198312130321092a5a19561957193215381436532549153914391a971a251
private theorem box18909_15_gram25_checked : box18909_15_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram25_run (by decide +kernel)

private def box18909_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram24_right.bind (run row18909Orientation.signs 32 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391a291a9716071926140518541a0315031a02121303210a397219692a5a3956395a1956195619471937093645381436532549153914391a971a251905190312130))).map Grid.toRows)
private def box18909_15_gram26_run0 : Option (Grid 12) := box18909_15_gram26_run0Rows.map Grid.ofRows
private theorem box18909_15_gram26_run0_eq : (box18909_15_gram24_right.bind (run row18909Orientation.signs 32 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391a291a9716071926140518541a0315031a02121303210a397219692a5a3956395a1956195619471937093645381436532549153914391a971a251905190312130)) = box18909_15_gram26_run0 := by decide +kernel

private def box18909_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram26_run0.bind (run row18909Orientation.signs 16 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391))).map Grid.toRows)
private def box18909_15_gram26_run32 : Option (Grid 12) := box18909_15_gram26_run32Rows.map Grid.ofRows
private theorem box18909_15_gram26_run32_eq : (box18909_15_gram26_run0.bind (run row18909Orientation.signs 16 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391)) = box18909_15_gram26_run32 := by decide +kernel

private theorem box18909_15_gram26_run : box18909_15_gram24_right.bind (run row18909Orientation.signs 48 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391a291a9716071926140518541a0315031a02121303210a397219692a5a3956395a1956195619471937093645381436532549153914391a971a251905190312130) = box18909_15_gram26_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391a291a9716071926140518541a0315031a02121303210a397219692a5a3956395a1956195619471937093645381436532549153914391a971a251905190312130 box18909_15_gram26_run0_eq (box18909_15_gram26_run32_eq)

def box18909_15_gram26 : Tree 12 := .close 48 0xa680a860864086baa6b8a8b6a895869564959853a05260526532a69165916391a291a9716071926140518541a0315031a02121303210a397219692a5a3956395a1956195619471937093645381436532549153914391a971a251905190312130
private theorem box18909_15_gram26_checked : box18909_15_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram26_run (by decide +kernel)

def box18909_15_gram24 : Tree 12 := .split 11 0x6395a195a971a195a971a195a971a195a97575937193 1 9 (41044963489531) box18909_15_gram25 box18909_15_gram26
private theorem box18909_15_gram24_checked : box18909_15_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram24_run box18909_15_gram24_left_eq box18909_15_gram24_right_eq box18909_15_gram25_checked box18909_15_gram26_checked

def box18909_15_gram20 : Tree 12 := .split 2 0x43807591 3 9 (-120479299714482) box18909_15_gram21 box18909_15_gram24
private theorem box18909_15_gram20_checked : box18909_15_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram20_run box18909_15_gram20_left_eq box18909_15_gram20_right_eq box18909_15_gram21_checked box18909_15_gram24_checked

def box18909_15_gram14 : Tree 12 := .split 11 0x72637691769363956152653263956532639061949051 5 9 (52459105249102) box18909_15_gram15 box18909_15_gram20
private theorem box18909_15_gram14_checked : box18909_15_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram14_run box18909_15_gram14_left_eq box18909_15_gram14_right_eq box18909_15_gram15_checked box18909_15_gram20_checked

private def box18909_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram13_right.bind (run row18909Orientation.signs 31 0x6352659163913210219663956195619464539253653263913210639561946453215361526532935143515431639021303210215354915391439190519031))).map Grid.toRows)
private def box18909_15_gram27_run0 : Option (Grid 12) := box18909_15_gram27_run0Rows.map Grid.ofRows
private theorem box18909_15_gram27_run0_eq : (box18909_15_gram13_right.bind (run row18909Orientation.signs 31 0x6352659163913210219663956195619464539253653263913210639561946453215361526532935143515431639021303210215354915391439190519031)) = box18909_15_gram27_run0 := by decide +kernel

private theorem box18909_15_gram27_run : box18909_15_gram13_right.bind (run row18909Orientation.signs 31 0x6352659163913210219663956195619464539253653263913210639561946453215361526532935143515431639021303210215354915391439190519031) = box18909_15_gram27_run0 :=
  box18909_15_gram27_run0_eq

def box18909_15_gram27 : Tree 12 := .close 31 0x6352659163913210219663956195619464539253653263913210639561946453215361526532935143515431639021303210215354915391439190519031
private theorem box18909_15_gram27_checked : box18909_15_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram27_run (by decide +kernel)

def box18909_15_gram13 : Tree 12 := .split 0 0x0 1 9 (52213555025461) box18909_15_gram14 box18909_15_gram27
private theorem box18909_15_gram13_checked : box18909_15_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram13_run box18909_15_gram13_left_eq box18909_15_gram13_right_eq box18909_15_gram14_checked box18909_15_gram27_checked

def box18909_15_gram11 : Tree 12 := .split 0 0x0 3 9 (-138572547640748) box18909_15_gram12 box18909_15_gram13
theorem box18909_15_gram11_checked : box18909_15_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram11_run box18909_15_gram11_left_eq box18909_15_gram11_right_eq box18909_15_gram12_checked box18909_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
