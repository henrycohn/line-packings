module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram658_right.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1))).map Grid.toRows)
private def box27686_17_gram666_run0 : Option (Grid 12) := box27686_17_gram666_run0Rows.map Grid.ofRows
private theorem box27686_17_gram666_run0_eq : (box27686_17_gram658_right.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1)) = box27686_17_gram666_run0 := by decide +kernel

private theorem box27686_17_gram666_run : box27686_17_gram658_right.bind (run row27686Orientation.signs 6 0x817387a1817387a1817387a1) = box27686_17_gram666_run0 :=
  box27686_17_gram666_run0_eq

private def box27686_17_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram666_run0 0 0 1 7 (-45816331701843) false).map Grid.toRows)
private def box27686_17_gram666_left : Option (Grid 12) := box27686_17_gram666_leftRows.map Grid.ofRows
private theorem box27686_17_gram666_left_eq : splitChild? row27686Orientation.signs box27686_17_gram666_run0 0 0 1 7 (-45816331701843) false = box27686_17_gram666_left := by decide +kernel

private def box27686_17_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram666_run0 0 0 1 7 (-45816331701843) true).map Grid.toRows)
private def box27686_17_gram666_right : Option (Grid 12) := box27686_17_gram666_rightRows.map Grid.ofRows
private theorem box27686_17_gram666_right_eq : splitChild? row27686Orientation.signs box27686_17_gram666_run0 0 0 1 7 (-45816331701843) true = box27686_17_gram666_right := by decide +kernel

private def box27686_17_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram666_left.bind (run row27686Orientation.signs 32 0x71a881a7a1877184817487a1847187418490981071949174819397839173807387a184a18091903140319810917481939783917387a14391809191809810917497838173807387a1984084a78173807387a1a471847143717031))).map Grid.toRows)
private def box27686_17_gram667_run0 : Option (Grid 12) := box27686_17_gram667_run0Rows.map Grid.ofRows
private theorem box27686_17_gram667_run0_eq : (box27686_17_gram666_left.bind (run row27686Orientation.signs 32 0x71a881a7a1877184817487a1847187418490981071949174819397839173807387a184a18091903140319810917481939783917387a14391809191809810917497838173807387a1984084a78173807387a1a471847143717031)) = box27686_17_gram667_run0 := by decide +kernel

private def box27686_17_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram667_run0.bind (run row27686Orientation.signs 13 0x71a881a7a1877184817487a18471874184909810719491748193))).map Grid.toRows)
private def box27686_17_gram667_run32 : Option (Grid 12) := box27686_17_gram667_run32Rows.map Grid.ofRows
private theorem box27686_17_gram667_run32_eq : (box27686_17_gram667_run0.bind (run row27686Orientation.signs 13 0x71a881a7a1877184817487a18471874184909810719491748193)) = box27686_17_gram667_run32 := by decide +kernel

private theorem box27686_17_gram667_run : box27686_17_gram666_left.bind (run row27686Orientation.signs 45 0x71a881a7a1877184817487a1847187418490981071949174819397839173807387a184a18091903140319810917481939783917387a14391809191809810917497838173807387a1984084a78173807387a1a471847143717031) = box27686_17_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x71a881a7a1877184817487a1847187418490981071949174819397839173807387a184a18091903140319810917481939783917387a14391809191809810917497838173807387a1984084a78173807387a1a471847143717031 box27686_17_gram667_run0_eq (box27686_17_gram667_run32_eq)

def box27686_17_gram667 : Tree 12 := .close 45 0x71a881a7a1877184817487a1847187418490981071949174819397839173807387a184a18091903140319810917481939783917387a14391809191809810917497838173807387a1984084a78173807387a1a471847143717031
private theorem box27686_17_gram667_checked : box27686_17_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram667_run (by decide +kernel)

private def box27686_17_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram666_right.bind (run row27686Orientation.signs 3 0x217332102173))).map Grid.toRows)
private def box27686_17_gram668_run0 : Option (Grid 12) := box27686_17_gram668_run0Rows.map Grid.ofRows
private theorem box27686_17_gram668_run0_eq : (box27686_17_gram666_right.bind (run row27686Orientation.signs 3 0x217332102173)) = box27686_17_gram668_run0 := by decide +kernel

private theorem box27686_17_gram668_run : box27686_17_gram666_right.bind (run row27686Orientation.signs 3 0x217332102173) = box27686_17_gram668_run0 :=
  box27686_17_gram668_run0_eq

private def box27686_17_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram668_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram668_left : Option (Grid 12) := box27686_17_gram668_leftRows.map Grid.ofRows
private theorem box27686_17_gram668_left_eq : splitChild? row27686Orientation.signs box27686_17_gram668_run0 0 0 1 10 (45816331701842) false = box27686_17_gram668_left := by decide +kernel

private def box27686_17_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram668_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram668_right : Option (Grid 12) := box27686_17_gram668_rightRows.map Grid.ofRows
private theorem box27686_17_gram668_right_eq : splitChild? row27686Orientation.signs box27686_17_gram668_run0 0 0 1 10 (45816331701842) true = box27686_17_gram668_right := by decide +kernel

private def box27686_17_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram668_left.bind (run row27686Orientation.signs 12 0x637221303210217321303210217387a175a1a47121303210))).map Grid.toRows)
private def box27686_17_gram669_run0 : Option (Grid 12) := box27686_17_gram669_run0Rows.map Grid.ofRows
private theorem box27686_17_gram669_run0_eq : (box27686_17_gram668_left.bind (run row27686Orientation.signs 12 0x637221303210217321303210217387a175a1a47121303210)) = box27686_17_gram669_run0 := by decide +kernel

private theorem box27686_17_gram669_run : box27686_17_gram668_left.bind (run row27686Orientation.signs 12 0x637221303210217321303210217387a175a1a47121303210) = box27686_17_gram669_run0 :=
  box27686_17_gram669_run0_eq

private def box27686_17_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram669_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram669_left : Option (Grid 12) := box27686_17_gram669_leftRows.map Grid.ofRows
private theorem box27686_17_gram669_left_eq : splitChild? row27686Orientation.signs box27686_17_gram669_run0 0 0 3 7 (52111280490072) false = box27686_17_gram669_left := by decide +kernel

private def box27686_17_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram669_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram669_right : Option (Grid 12) := box27686_17_gram669_rightRows.map Grid.ofRows
private theorem box27686_17_gram669_right_eq : splitChild? row27686Orientation.signs box27686_17_gram669_run0 0 0 3 7 (52111280490072) true = box27686_17_gram669_right := by decide +kernel

private def box27686_17_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram669_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a1637184903210618263724081987184902130321084a76187b79491749783b183827381732173807376536372703287a1918086709830213032108173217380737653607270327031))).map Grid.toRows)
private def box27686_17_gram670_run0 : Option (Grid 12) := box27686_17_gram670_run0Rows.map Grid.ofRows
private theorem box27686_17_gram670_run0_eq : (box27686_17_gram669_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a1637184903210618263724081987184902130321084a76187b79491749783b183827381732173807376536372703287a1918086709830213032108173217380737653607270327031)) = box27686_17_gram670_run0 := by decide +kernel

private def box27686_17_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram670_run0.bind (run row27686Orientation.signs 23 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a16371849032106182))).map Grid.toRows)
private def box27686_17_gram670_run32 : Option (Grid 12) := box27686_17_gram670_run32Rows.map Grid.ofRows
private theorem box27686_17_gram670_run32_eq : (box27686_17_gram670_run0.bind (run row27686Orientation.signs 23 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a16371849032106182)) = box27686_17_gram670_run32 := by decide +kernel

private theorem box27686_17_gram670_run : box27686_17_gram669_left.bind (run row27686Orientation.signs 55 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a1637184903210618263724081987184902130321084a76187b79491749783b183827381732173807376536372703287a1918086709830213032108173217380737653607270327031) = box27686_17_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a1637184903210618263724081987184902130321084a76187b79491749783b183827381732173807376536372703287a1918086709830213032108173217380737653607270327031 box27686_17_gram670_run0_eq (box27686_17_gram670_run32_eq)

def box27686_17_gram670 : Tree 12 := .close 55 0x31203287218782b6b27671948673917363727632b7816387b184978386726372763287a184a1637184903210618263724081987184902130321084a76187b79491749783b183827381732173807376536372703287a1918086709830213032108173217380737653607270327031
private theorem box27686_17_gram670_checked : box27686_17_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram669_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram670_run (by decide +kernel)

private def box27686_17_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram669_right.bind (run row27686Orientation.signs 14 0xb79491746372321084a797838173765387a198308173217380737031))).map Grid.toRows)
private def box27686_17_gram671_run0 : Option (Grid 12) := box27686_17_gram671_run0Rows.map Grid.ofRows
private theorem box27686_17_gram671_run0_eq : (box27686_17_gram669_right.bind (run row27686Orientation.signs 14 0xb79491746372321084a797838173765387a198308173217380737031)) = box27686_17_gram671_run0 := by decide +kernel

private theorem box27686_17_gram671_run : box27686_17_gram669_right.bind (run row27686Orientation.signs 14 0xb79491746372321084a797838173765387a198308173217380737031) = box27686_17_gram671_run0 :=
  box27686_17_gram671_run0_eq

private def box27686_17_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram671_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram671_left : Option (Grid 12) := box27686_17_gram671_leftRows.map Grid.ofRows
private theorem box27686_17_gram671_left_eq : splitChild? row27686Orientation.signs box27686_17_gram671_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram671_left := by decide +kernel

private def box27686_17_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram671_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram671_right : Option (Grid 12) := box27686_17_gram671_rightRows.map Grid.ofRows
private theorem box27686_17_gram671_right_eq : splitChild? row27686Orientation.signs box27686_17_gram671_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram671_right := by decide +kernel

private def box27686_17_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram671_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a198718471437197314387917497839173817387a184a19871a4718490))).map Grid.toRows)
private def box27686_17_gram672_run0 : Option (Grid 12) := box27686_17_gram672_run0Rows.map Grid.ofRows
private theorem box27686_17_gram672_run0_eq : (box27686_17_gram671_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a198718471437197314387917497839173817387a184a19871a4718490)) = box27686_17_gram672_run0 := by decide +kernel

private theorem box27686_17_gram672_run : box27686_17_gram671_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a198718471437197314387917497839173817387a184a19871a4718490) = box27686_17_gram672_run0 :=
  box27686_17_gram672_run0_eq

def box27686_17_gram672 : Tree 12 := .close 20 0x9184849381939183817387a198718471437197314387917497839173817387a184a19871a4718490
private theorem box27686_17_gram672_checked : box27686_17_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram672_run (by decide +kernel)

private def box27686_17_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram671_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b1848673817363727632637184909840213032106187b1836372763287a14081637121306320321061878173217380737653607287a175a184a1a4715371754170318490))).map Grid.toRows)
private def box27686_17_gram673_run0 : Option (Grid 12) := box27686_17_gram673_run0Rows.map Grid.ofRows
private theorem box27686_17_gram673_run0_eq : (box27686_17_gram671_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b1848673817363727632637184909840213032106187b1836372763287a14081637121306320321061878173217380737653607287a175a184a1a4715371754170318490)) = box27686_17_gram673_run0 := by decide +kernel

private def box27686_17_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram673_run0.bind (run row27686Orientation.signs 11 0x82b6b2768673827363727632b78132106387b1848673))).map Grid.toRows)
private def box27686_17_gram673_run32 : Option (Grid 12) := box27686_17_gram673_run32Rows.map Grid.ofRows
private theorem box27686_17_gram673_run32_eq : (box27686_17_gram673_run0.bind (run row27686Orientation.signs 11 0x82b6b2768673827363727632b78132106387b1848673)) = box27686_17_gram673_run32 := by decide +kernel

private theorem box27686_17_gram673_run : box27686_17_gram671_right.bind (run row27686Orientation.signs 43 0x82b6b2768673827363727632b78132106387b1848673817363727632637184909840213032106187b1836372763287a14081637121306320321061878173217380737653607287a175a184a1a4715371754170318490) = box27686_17_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x82b6b2768673827363727632b78132106387b1848673817363727632637184909840213032106187b1836372763287a14081637121306320321061878173217380737653607287a175a184a1a4715371754170318490 box27686_17_gram673_run0_eq (box27686_17_gram673_run32_eq)

def box27686_17_gram673 : Tree 12 := .close 43 0x82b6b2768673827363727632b78132106387b1848673817363727632637184909840213032106187b1836372763287a14081637121306320321061878173217380737653607287a175a184a1a4715371754170318490
private theorem box27686_17_gram673_checked : box27686_17_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram671_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram673_run (by decide +kernel)

def box27686_17_gram671 : Tree 12 := .split 14 0xb79491746372321084a797838173765387a198308173217380737031 1 7 (-34295154944767) box27686_17_gram672 box27686_17_gram673
private theorem box27686_17_gram671_checked : box27686_17_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram671_run box27686_17_gram671_left_eq box27686_17_gram671_right_eq box27686_17_gram672_checked box27686_17_gram673_checked

def box27686_17_gram669 : Tree 12 := .split 12 0x637221303210217321303210217387a175a1a47121303210 3 7 (52111280490072) box27686_17_gram670 box27686_17_gram671
private theorem box27686_17_gram669_checked : box27686_17_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram668_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram669_run box27686_17_gram669_left_eq box27686_17_gram669_right_eq box27686_17_gram670_checked box27686_17_gram671_checked

private def box27686_17_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram668_right.bind (run row27686Orientation.signs 10 0x3210217387a1213032108173217375a121303210))).map Grid.toRows)
private def box27686_17_gram674_run0 : Option (Grid 12) := box27686_17_gram674_run0Rows.map Grid.ofRows
private theorem box27686_17_gram674_run0_eq : (box27686_17_gram668_right.bind (run row27686Orientation.signs 10 0x3210217387a1213032108173217375a121303210)) = box27686_17_gram674_run0 := by decide +kernel

private theorem box27686_17_gram674_run : box27686_17_gram668_right.bind (run row27686Orientation.signs 10 0x3210217387a1213032108173217375a121303210) = box27686_17_gram674_run0 :=
  box27686_17_gram674_run0_eq

private def box27686_17_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram674_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram674_left : Option (Grid 12) := box27686_17_gram674_leftRows.map Grid.ofRows
private theorem box27686_17_gram674_left_eq : splitChild? row27686Orientation.signs box27686_17_gram674_run0 0 0 3 7 (52111280490072) false = box27686_17_gram674_left := by decide +kernel

private def box27686_17_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram674_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram674_right : Option (Grid 12) := box27686_17_gram674_rightRows.map Grid.ofRows
private theorem box27686_17_gram674_right_eq : splitChild? row27686Orientation.signs box27686_17_gram674_run0 0 0 3 7 (52111280490072) true = box27686_17_gram674_right := by decide +kernel

private def box27686_17_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram674_left.bind (run row27686Orientation.signs 32 0x213032102173637285a1983021303210213032108573817321738073765386726372703287a1213032108273817321737653637287a1213032108173217376535371))).map Grid.toRows)
private def box27686_17_gram675_run0 : Option (Grid 12) := box27686_17_gram675_run0Rows.map Grid.ofRows
private theorem box27686_17_gram675_run0_eq : (box27686_17_gram674_left.bind (run row27686Orientation.signs 32 0x213032102173637285a1983021303210213032108573817321738073765386726372703287a1213032108273817321737653637287a1213032108173217376535371)) = box27686_17_gram675_run0 := by decide +kernel

private def box27686_17_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram675_run0.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_17_gram675_run32 : Option (Grid 12) := box27686_17_gram675_run32Rows.map Grid.ofRows
private theorem box27686_17_gram675_run32_eq : (box27686_17_gram675_run0.bind (run row27686Orientation.signs 1 0x2130)) = box27686_17_gram675_run32 := by decide +kernel

private theorem box27686_17_gram675_run : box27686_17_gram674_left.bind (run row27686Orientation.signs 33 0x213032102173637285a1983021303210213032108573817321738073765386726372703287a1213032108273817321737653637287a1213032108173217376535371) = box27686_17_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x213032102173637285a1983021303210213032108573817321738073765386726372703287a1213032108273817321737653637287a1213032108173217376535371 box27686_17_gram675_run0_eq (box27686_17_gram675_run32_eq)

private def box27686_17_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram675_run32 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram675_left : Option (Grid 12) := box27686_17_gram675_leftRows.map Grid.ofRows
private theorem box27686_17_gram675_left_eq : splitChild? row27686Orientation.signs box27686_17_gram675_run32 0 0 1 7 (-34295154944767) false = box27686_17_gram675_left := by decide +kernel

private def box27686_17_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram675_run32 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram675_right : Option (Grid 12) := box27686_17_gram675_rightRows.map Grid.ofRows
private theorem box27686_17_gram675_right_eq : splitChild? row27686Orientation.signs box27686_17_gram675_run32 0 0 1 7 (-34295154944767) true = box27686_17_gram675_right := by decide +kernel

private def box27686_17_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram675_left.bind (run row27686Orientation.signs 32 0x98b696a5a6738673957363527632a981a9719871954153419731918063b996b8b39891749783987154714371973190318621918043a761a5a6859174978385738273527381736173807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_17_gram676_run0 : Option (Grid 12) := box27686_17_gram676_run0Rows.map Grid.ofRows
private theorem box27686_17_gram676_run0_eq : (box27686_17_gram675_left.bind (run row27686Orientation.signs 32 0x98b696a5a6738673957363527632a981a9719871954153419731918063b996b8b39891749783987154714371973190318621918043a761a5a6859174978385738273527381736173807387a175a1a471a37153717031)) = box27686_17_gram676_run0 := by decide +kernel

private def box27686_17_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram676_run0.bind (run row27686Orientation.signs 11 0x98b696a5a6738673957363527632a981a97198719541))).map Grid.toRows)
private def box27686_17_gram676_run32 : Option (Grid 12) := box27686_17_gram676_run32Rows.map Grid.ofRows
private theorem box27686_17_gram676_run32_eq : (box27686_17_gram676_run0.bind (run row27686Orientation.signs 11 0x98b696a5a6738673957363527632a981a97198719541)) = box27686_17_gram676_run32 := by decide +kernel

private theorem box27686_17_gram676_run : box27686_17_gram675_left.bind (run row27686Orientation.signs 43 0x98b696a5a6738673957363527632a981a9719871954153419731918063b996b8b39891749783987154714371973190318621918043a761a5a6859174978385738273527381736173807387a175a1a471a37153717031) = box27686_17_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696a5a6738673957363527632a981a9719871954153419731918063b996b8b39891749783987154714371973190318621918043a761a5a6859174978385738273527381736173807387a175a1a471a37153717031 box27686_17_gram676_run0_eq (box27686_17_gram676_run32_eq)

def box27686_17_gram676 : Tree 12 := .close 43 0x98b696a5a6738673957363527632a981a9719871954153419731918063b996b8b39891749783987154714371973190318621918043a761a5a6859174978385738273527381736173807387a175a1a471a37153717031
private theorem box27686_17_gram676_checked : box27686_17_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram676_run (by decide +kernel)

private def box27686_17_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram675_right.bind (run row27686Orientation.signs 32 0x5362532121306387528686738273763287a1321063a8a6858573527381732173a653635287a18571537186212130612032108273527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_17_gram677_run0 : Option (Grid 12) := box27686_17_gram677_run0Rows.map Grid.ofRows
private theorem box27686_17_gram677_run0_eq : (box27686_17_gram675_right.bind (run row27686Orientation.signs 32 0x5362532121306387528686738273763287a1321063a8a6858573527381732173a653635287a18571537186212130612032108273527381732173607287a175a1a37153717031)) = box27686_17_gram677_run0 := by decide +kernel

private def box27686_17_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram677_run0.bind (run row27686Orientation.signs 3 0x536253212130))).map Grid.toRows)
private def box27686_17_gram677_run32 : Option (Grid 12) := box27686_17_gram677_run32Rows.map Grid.ofRows
private theorem box27686_17_gram677_run32_eq : (box27686_17_gram677_run0.bind (run row27686Orientation.signs 3 0x536253212130)) = box27686_17_gram677_run32 := by decide +kernel

private theorem box27686_17_gram677_run : box27686_17_gram675_right.bind (run row27686Orientation.signs 35 0x5362532121306387528686738273763287a1321063a8a6858573527381732173a653635287a18571537186212130612032108273527381732173607287a175a1a37153717031) = box27686_17_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x5362532121306387528686738273763287a1321063a8a6858573527381732173a653635287a18571537186212130612032108273527381732173607287a175a1a37153717031 box27686_17_gram677_run0_eq (box27686_17_gram677_run32_eq)

def box27686_17_gram677 : Tree 12 := .close 35 0x5362532121306387528686738273763287a1321063a8a6858573527381732173a653635287a18571537186212130612032108273527381732173607287a175a1a37153717031
private theorem box27686_17_gram677_checked : box27686_17_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram677_run (by decide +kernel)

def box27686_17_gram675 : Tree 12 := .split 33 0x213032102173637285a1983021303210213032108573817321738073765386726372703287a1213032108273817321737653637287a1213032108173217376535371 1 7 (-34295154944767) box27686_17_gram676 box27686_17_gram677
private theorem box27686_17_gram675_checked : box27686_17_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram675_run box27686_17_gram675_left_eq box27686_17_gram675_right_eq box27686_17_gram676_checked box27686_17_gram677_checked

private def box27686_17_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram674_right.bind (run row27686Orientation.signs 14 0x98303210807363727032213032107653637287a12130321081732173))).map Grid.toRows)
private def box27686_17_gram678_run0 : Option (Grid 12) := box27686_17_gram678_run0Rows.map Grid.ofRows
private theorem box27686_17_gram678_run0_eq : (box27686_17_gram674_right.bind (run row27686Orientation.signs 14 0x98303210807363727032213032107653637287a12130321081732173)) = box27686_17_gram678_run0 := by decide +kernel

private theorem box27686_17_gram678_run : box27686_17_gram674_right.bind (run row27686Orientation.signs 14 0x98303210807363727032213032107653637287a12130321081732173) = box27686_17_gram678_run0 :=
  box27686_17_gram678_run0_eq

private def box27686_17_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram678_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram678_left : Option (Grid 12) := box27686_17_gram678_leftRows.map Grid.ofRows
private theorem box27686_17_gram678_left_eq : splitChild? row27686Orientation.signs box27686_17_gram678_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram678_left := by decide +kernel

private def box27686_17_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram678_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram678_right : Option (Grid 12) := box27686_17_gram678_rightRows.map Grid.ofRows
private theorem box27686_17_gram678_right_eq : splitChild? row27686Orientation.signs box27686_17_gram678_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram678_right := by decide +kernel

private def box27686_17_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram678_left.bind (run row27686Orientation.signs 32 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b3989174849381939783867381732173807376538672637287a184a1987154715371437197319031849091809810321043a7917497838273817321738073765387a175a1a471a371637153717031))).map Grid.toRows)
private def box27686_17_gram679_run0 : Option (Grid 12) := box27686_17_gram679_run0Rows.map Grid.ofRows
private theorem box27686_17_gram679_run0_eq : (box27686_17_gram678_left.bind (run row27686Orientation.signs 32 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b3989174849381939783867381732173807376538672637287a184a1987154715371437197319031849091809810321043a7917497838273817321738073765387a175a1a471a371637153717031)) = box27686_17_gram679_run0 := by decide +kernel

private def box27686_17_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram679_run0.bind (run row27686Orientation.signs 32 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b398917484938193978386738173))).map Grid.toRows)
private def box27686_17_gram679_run32 : Option (Grid 12) := box27686_17_gram679_run32Rows.map Grid.ofRows
private theorem box27686_17_gram679_run32_eq : (box27686_17_gram679_run0.bind (run row27686Orientation.signs 32 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b398917484938193978386738173)) = box27686_17_gram679_run32 := by decide +kernel

private def box27686_17_gram679_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram679_run32.bind (run row27686Orientation.signs 16 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398))).map Grid.toRows)
private def box27686_17_gram679_run64 : Option (Grid 12) := box27686_17_gram679_run64Rows.map Grid.ofRows
private theorem box27686_17_gram679_run64_eq : (box27686_17_gram679_run32.bind (run row27686Orientation.signs 16 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398)) = box27686_17_gram679_run64 := by decide +kernel

private theorem box27686_17_gram679_run : box27686_17_gram678_left.bind (run row27686Orientation.signs 80 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b3989174849381939783867381732173807376538672637287a184a1987154715371437197319031849091809810321043a7917497838273817321738073765387a175a1a471a371637153717031) = box27686_17_gram679_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b3989174849381939783867381732173807376538672637287a184a1987154715371437197319031849091809810321043a7917497838273817321738073765387a175a1a471a371637153717031 box27686_17_gram679_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b398917484938193978386738173 box27686_17_gram679_run32_eq (box27686_17_gram679_run64_eq))

def box27686_17_gram679 : Tree 12 := .close 80 0xb5939573b56375636372b562b3627632b2a1ba81a2719541321063b996b8b398b1987194b184917481939783b18391838673a2735273817321736372763287a1987184715341973191809810321063b996b8b3989174849381939783867381732173807376538672637287a184a1987154715371437197319031849091809810321043a7917497838273817321738073765387a175a1a471a371637153717031
private theorem box27686_17_gram679_checked : box27686_17_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram679_run (by decide +kernel)

private def box27686_17_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram678_right.bind (run row27686Orientation.signs 32 0x8271826161872186817661758673827361737563635276323210638752868673763287a1637121303210618263528621213061a5a68585738273527381736173635232105273867287a18571537121303210827381732173765375a1))).map Grid.toRows)
private def box27686_17_gram680_run0 : Option (Grid 12) := box27686_17_gram680_run0Rows.map Grid.ofRows
private theorem box27686_17_gram680_run0_eq : (box27686_17_gram678_right.bind (run row27686Orientation.signs 32 0x8271826161872186817661758673827361737563635276323210638752868673763287a1637121303210618263528621213061a5a68585738273527381736173635232105273867287a18571537121303210827381732173765375a1)) = box27686_17_gram680_run0 := by decide +kernel

private def box27686_17_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram680_run0.bind (run row27686Orientation.signs 14 0x82718261618721868176617586738273617375636352763232106387))).map Grid.toRows)
private def box27686_17_gram680_run32 : Option (Grid 12) := box27686_17_gram680_run32Rows.map Grid.ofRows
private theorem box27686_17_gram680_run32_eq : (box27686_17_gram680_run0.bind (run row27686Orientation.signs 14 0x82718261618721868176617586738273617375636352763232106387)) = box27686_17_gram680_run32 := by decide +kernel

private theorem box27686_17_gram680_run : box27686_17_gram678_right.bind (run row27686Orientation.signs 46 0x8271826161872186817661758673827361737563635276323210638752868673763287a1637121303210618263528621213061a5a68585738273527381736173635232105273867287a18571537121303210827381732173765375a1) = box27686_17_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8271826161872186817661758673827361737563635276323210638752868673763287a1637121303210618263528621213061a5a68585738273527381736173635232105273867287a18571537121303210827381732173765375a1 box27686_17_gram680_run0_eq (box27686_17_gram680_run32_eq)

def box27686_17_gram680 : Tree 12 := .close 46 0x8271826161872186817661758673827361737563635276323210638752868673763287a1637121303210618263528621213061a5a68585738273527381736173635232105273867287a18571537121303210827381732173765375a1
private theorem box27686_17_gram680_checked : box27686_17_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram678_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram680_run (by decide +kernel)

def box27686_17_gram678 : Tree 12 := .split 14 0x98303210807363727032213032107653637287a12130321081732173 1 7 (-34295154944767) box27686_17_gram679 box27686_17_gram680
private theorem box27686_17_gram678_checked : box27686_17_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram678_run box27686_17_gram678_left_eq box27686_17_gram678_right_eq box27686_17_gram679_checked box27686_17_gram680_checked

def box27686_17_gram674 : Tree 12 := .split 10 0x3210217387a1213032108173217375a121303210 3 7 (52111280490072) box27686_17_gram675 box27686_17_gram678
private theorem box27686_17_gram674_checked : box27686_17_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram674_run box27686_17_gram674_left_eq box27686_17_gram674_right_eq box27686_17_gram675_checked box27686_17_gram678_checked

def box27686_17_gram668 : Tree 12 := .split 3 0x217332102173 1 10 (45816331701842) box27686_17_gram669 box27686_17_gram674
private theorem box27686_17_gram668_checked : box27686_17_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram668_run box27686_17_gram668_left_eq box27686_17_gram668_right_eq box27686_17_gram669_checked box27686_17_gram674_checked

def box27686_17_gram666 : Tree 12 := .split 6 0x817387a1817387a1817387a1 1 7 (-45816331701843) box27686_17_gram667 box27686_17_gram668
theorem box27686_17_gram666_checked : box27686_17_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram666_run box27686_17_gram666_left_eq box27686_17_gram666_right_eq box27686_17_gram667_checked box27686_17_gram668_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
