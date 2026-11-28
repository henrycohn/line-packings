module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27501_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27501_3_start : Option (Grid 12) := box27501_3_startRows.map Grid.ofRows
private theorem box27501_3_start_eq : (some (angleStart row27501Pattern row27501Cuts (204896190859312, 205265626766245))) = box27501_3_start := by decide +kernel

private def box27501_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_start.bind (run row27501Orientation.signs 29 0x609492537062965050616051762165215021321071b8a6b5b265b1652165609465219650609521656051652150217395b3759275216565212150))).map Grid.toRows)
private def box27501_3_gram0_run0 : Option (Grid 12) := box27501_3_gram0_run0Rows.map Grid.ofRows
private theorem box27501_3_gram0_run0_eq : (box27501_3_start.bind (run row27501Orientation.signs 29 0x609492537062965050616051762165215021321071b8a6b5b265b1652165609465219650609521656051652150217395b3759275216565212150)) = box27501_3_gram0_run0 := by decide +kernel

private theorem box27501_3_gram0_run : box27501_3_start.bind (run row27501Orientation.signs 29 0x609492537062965050616051762165215021321071b8a6b5b265b1652165609465219650609521656051652150217395b3759275216565212150) = box27501_3_gram0_run0 :=
  box27501_3_gram0_run0_eq

private def box27501_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram0_run0 0 0 0 7 (92369254408904) false).map Grid.toRows)
private def box27501_3_gram0_left : Option (Grid 12) := box27501_3_gram0_leftRows.map Grid.ofRows
private theorem box27501_3_gram0_left_eq : splitChild? row27501Orientation.signs box27501_3_gram0_run0 0 0 0 7 (92369254408904) false = box27501_3_gram0_left := by decide +kernel

private def box27501_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram0_run0 0 0 0 7 (92369254408904) true).map Grid.toRows)
private def box27501_3_gram0_right : Option (Grid 12) := box27501_3_gram0_rightRows.map Grid.ofRows
private theorem box27501_3_gram0_right_eq : splitChild? row27501Orientation.signs box27501_3_gram0_run0 0 0 0 7 (92369254408904) true = box27501_3_gram0_right := by decide +kernel

private def box27501_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram0_left.bind (run row27501Orientation.signs 1 0x7130))).map Grid.toRows)
private def box27501_3_gram1_run0 : Option (Grid 12) := box27501_3_gram1_run0Rows.map Grid.ofRows
private theorem box27501_3_gram1_run0_eq : (box27501_3_gram0_left.bind (run row27501Orientation.signs 1 0x7130)) = box27501_3_gram1_run0 := by decide +kernel

private theorem box27501_3_gram1_run : box27501_3_gram0_left.bind (run row27501Orientation.signs 1 0x7130) = box27501_3_gram1_run0 :=
  box27501_3_gram1_run0_eq

private def box27501_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram1_run0 0 0 1 7 (-130819867208609) false).map Grid.toRows)
private def box27501_3_gram1_left : Option (Grid 12) := box27501_3_gram1_leftRows.map Grid.ofRows
private theorem box27501_3_gram1_left_eq : splitChild? row27501Orientation.signs box27501_3_gram1_run0 0 0 1 7 (-130819867208609) false = box27501_3_gram1_left := by decide +kernel

private def box27501_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram1_run0 0 0 1 7 (-130819867208609) true).map Grid.toRows)
private def box27501_3_gram1_right : Option (Grid 12) := box27501_3_gram1_rightRows.map Grid.ofRows
private theorem box27501_3_gram1_right_eq : splitChild? row27501Orientation.signs box27501_3_gram1_run0 0 0 1 7 (-130819867208609) true = box27501_3_gram1_right := by decide +kernel

private def box27501_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram1_left.bind (run row27501Orientation.signs 32 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621632196502130321065bab186a6b5639461747653b06286a1a681862165216321435021303210b287a175917561742173765386726372a7815471827132717621))).map Grid.toRows)
private def box27501_3_gram2_run0 : Option (Grid 12) := box27501_3_gram2_run0Rows.map Grid.ofRows
private theorem box27501_3_gram2_run0_eq : (box27501_3_gram1_left.bind (run row27501Orientation.signs 32 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621632196502130321065bab186a6b5639461747653b06286a1a681862165216321435021303210b287a175917561742173765386726372a7815471827132717621)) = box27501_3_gram2_run0 := by decide +kernel

private def box27501_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram2_run0.bind (run row27501Orientation.signs 32 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621))).map Grid.toRows)
private def box27501_3_gram2_run32 : Option (Grid 12) := box27501_3_gram2_run32Rows.map Grid.ofRows
private theorem box27501_3_gram2_run32_eq : (box27501_3_gram2_run0.bind (run row27501Orientation.signs 32 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621)) = box27501_3_gram2_run32 := by decide +kernel

private def box27501_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram2_run32.bind (run row27501Orientation.signs 14 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a261))).map Grid.toRows)
private def box27501_3_gram2_run64 : Option (Grid 12) := box27501_3_gram2_run64Rows.map Grid.ofRows
private theorem box27501_3_gram2_run64_eq : (box27501_3_gram2_run32.bind (run row27501Orientation.signs 14 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a261)) = box27501_3_gram2_run64 := by decide +kernel

private theorem box27501_3_gram2_run : box27501_3_gram1_left.bind (run row27501Orientation.signs 78 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621632196502130321065bab186a6b5639461747653b06286a1a681862165216321435021303210b287a175917561742173765386726372a7815471827132717621) = box27501_3_gram2_run64 :=
  run_from_eq row27501Orientation.signs 32 46 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621632196502130321065bab186a6b5639461747653b06286a1a681862165216321435021303210b287a175917561742173765386726372a7815471827132717621 box27501_3_gram2_run0_eq (run_from_eq row27501Orientation.signs 32 14 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621 box27501_3_gram2_run32_eq (box27501_3_gram2_run64_eq))

def box27501_3_gram2 : Tree 12 := .close 78 0x623163212130321063a932b6b386a386a6b5b2a5639586a1a281a2619631a6218621b321a32153212130b310321065baa2b6a6b5a1b5b265b165a281a26132612130321065bab186a6b5a1b56395b1656394617496537653a6818621632196502130321065bab186a6b5639461747653b06286a1a681862165216321435021303210b287a175917561742173765386726372a7815471827132717621
private theorem box27501_3_gram2_checked : box27501_3_gram2.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27501_3_gram2_run (by decide +kernel)

private def box27501_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram1_right.bind (run row27501Orientation.signs 12 0xb287b06282b1b287609482b19671a1b5b175917591747651))).map Grid.toRows)
private def box27501_3_gram3_run0 : Option (Grid 12) := box27501_3_gram3_run0Rows.map Grid.ofRows
private theorem box27501_3_gram3_run0_eq : (box27501_3_gram1_right.bind (run row27501Orientation.signs 12 0xb287b06282b1b287609482b19671a1b5b175917591747651)) = box27501_3_gram3_run0 := by decide +kernel

private theorem box27501_3_gram3_run : box27501_3_gram1_right.bind (run row27501Orientation.signs 12 0xb287b06282b1b287609482b19671a1b5b175917591747651) = box27501_3_gram3_run0 :=
  box27501_3_gram3_run0_eq

private def box27501_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram3_run0 0 0 0 7 (54598759782773) false).map Grid.toRows)
private def box27501_3_gram3_left : Option (Grid 12) := box27501_3_gram3_leftRows.map Grid.ofRows
private theorem box27501_3_gram3_left_eq : splitChild? row27501Orientation.signs box27501_3_gram3_run0 0 0 0 7 (54598759782773) false = box27501_3_gram3_left := by decide +kernel

private def box27501_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_3_gram3_run0 0 0 0 7 (54598759782773) true).map Grid.toRows)
private def box27501_3_gram3_right : Option (Grid 12) := box27501_3_gram3_rightRows.map Grid.ofRows
private theorem box27501_3_gram3_right_eq : splitChild? row27501Orientation.signs box27501_3_gram3_run0 0 0 0 7 (54598759782773) true = box27501_3_gram3_right := by decide +kernel

private def box27501_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram3_left.bind (run row27501Orientation.signs 32 0x769397637632326196317621632171302130321073b8b397b7a56395639461949653a7b1a781a7416521b3216321532143709170713021306320321073b8b287b2656521b37082702130b31080b7b097b97032709740))).map Grid.toRows)
private def box27501_3_gram4_run0 : Option (Grid 12) := box27501_3_gram4_run0Rows.map Grid.ofRows
private theorem box27501_3_gram4_run0_eq : (box27501_3_gram3_left.bind (run row27501Orientation.signs 32 0x769397637632326196317621632171302130321073b8b397b7a56395639461949653a7b1a781a7416521b3216321532143709170713021306320321073b8b287b2656521b37082702130b31080b7b097b97032709740)) = box27501_3_gram4_run0 := by decide +kernel

private def box27501_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram4_run0.bind (run row27501Orientation.signs 11 0x769397637632326196317621632171302130321073b8))).map Grid.toRows)
private def box27501_3_gram4_run32 : Option (Grid 12) := box27501_3_gram4_run32Rows.map Grid.ofRows
private theorem box27501_3_gram4_run32_eq : (box27501_3_gram4_run0.bind (run row27501Orientation.signs 11 0x769397637632326196317621632171302130321073b8)) = box27501_3_gram4_run32 := by decide +kernel

private theorem box27501_3_gram4_run : box27501_3_gram3_left.bind (run row27501Orientation.signs 43 0x769397637632326196317621632171302130321073b8b397b7a56395639461949653a7b1a781a7416521b3216321532143709170713021306320321073b8b287b2656521b37082702130b31080b7b097b97032709740) = box27501_3_gram4_run32 :=
  run_from_eq row27501Orientation.signs 32 11 0x769397637632326196317621632171302130321073b8b397b7a56395639461949653a7b1a781a7416521b3216321532143709170713021306320321073b8b287b2656521b37082702130b31080b7b097b97032709740 box27501_3_gram4_run0_eq (box27501_3_gram4_run32_eq)

def box27501_3_gram4 : Tree 12 := .close 43 0x769397637632326196317621632171302130321073b8b397b7a56395639461949653a7b1a781a7416521b3216321532143709170713021306320321073b8b287b2656521b37082702130b31080b7b097b97032709740
private theorem box27501_3_gram4_checked : box27501_3_gram4.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27501_3_gram4_run (by decide +kernel)

private def box27501_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram3_right.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670b3706370927021607620b310b28742769176a6b5a1b5b265b1656174976486726072b062706282b186a19670216086407640762080b760946072967176407620))).map Grid.toRows)
private def box27501_3_gram5_run0 : Option (Grid 12) := box27501_3_gram5_run0Rows.map Grid.ofRows
private theorem box27501_3_gram5_run0_eq : (box27501_3_gram3_right.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670b3706370927021607620b310b28742769176a6b5a1b5b265b1656174976486726072b062706282b186a19670216086407640762080b760946072967176407620)) = box27501_3_gram5_run0 := by decide +kernel

private def box27501_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram5_run0.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670))).map Grid.toRows)
private def box27501_3_gram5_run32 : Option (Grid 12) := box27501_3_gram5_run32Rows.map Grid.ofRows
private theorem box27501_3_gram5_run32_eq : (box27501_3_gram5_run0.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670)) = box27501_3_gram5_run32 := by decide +kernel

private def box27501_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram5_run32.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a6818261))).map Grid.toRows)
private def box27501_3_gram5_run64 : Option (Grid 12) := box27501_3_gram5_run64Rows.map Grid.ofRows
private theorem box27501_3_gram5_run64_eq : (box27501_3_gram5_run32.bind (run row27501Orientation.signs 32 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a6818261)) = box27501_3_gram5_run64 := by decide +kernel

private def box27501_3_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram5_run64.bind (run row27501Orientation.signs 19 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761))).map Grid.toRows)
private def box27501_3_gram5_run96 : Option (Grid 12) := box27501_3_gram5_run96Rows.map Grid.ofRows
private theorem box27501_3_gram5_run96_eq : (box27501_3_gram5_run64.bind (run row27501Orientation.signs 19 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761)) = box27501_3_gram5_run96 := by decide +kernel

private theorem box27501_3_gram5_run : box27501_3_gram3_right.bind (run row27501Orientation.signs 115 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670b3706370927021607620b310b28742769176a6b5a1b5b265b1656174976486726072b062706282b186a19670216086407640762080b760946072967176407620) = box27501_3_gram5_run96 :=
  run_from_eq row27501Orientation.signs 32 83 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670b3706370927021607620b310b28742769176a6b5a1b5b265b1656174976486726072b062706282b186a19670216086407640762080b760946072967176407620 box27501_3_gram5_run0_eq (run_from_eq row27501Orientation.signs 32 51 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670 box27501_3_gram5_run32_eq (run_from_eq row27501Orientation.signs 32 19 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a6818261 box27501_3_gram5_run64_eq (box27501_3_gram5_run96_eq)))

def box27501_3_gram5 : Tree 12 := .close 115 0x6132327073607630762063a973a8a386a6b563956174867260727062a35286a1a681a281a761a3615361a26182613261603176909670637021307620321065ba73b871b8b3975297a6b5a1b5b7a563959265b16561949764867260727062a7b186a1a68182613261a7416031b32176909670637092702160321065ba73b85297b287b1869176a6b5a1b56395b265b1656194617497649264867282b186a1a681b97165219670b3706370927021607620b310b28742769176a6b5a1b5b265b1656174976486726072b062706282b186a19670216086407640762080b760946072967176407620
private theorem box27501_3_gram5_checked : box27501_3_gram5.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27501_3_gram5_run (by decide +kernel)

def box27501_3_gram3 : Tree 12 := .split 12 0xb287b06282b1b287609482b19671a1b5b175917591747651 0 7 (54598759782773) box27501_3_gram4 box27501_3_gram5
private theorem box27501_3_gram3_checked : box27501_3_gram3.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27501_3_gram3_run box27501_3_gram3_left_eq box27501_3_gram3_right_eq box27501_3_gram4_checked box27501_3_gram5_checked

def box27501_3_gram1 : Tree 12 := .split 1 0x7130 1 7 (-130819867208609) box27501_3_gram2 box27501_3_gram3
private theorem box27501_3_gram1_checked : box27501_3_gram1.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27501_3_gram1_run box27501_3_gram1_left_eq box27501_3_gram1_right_eq box27501_3_gram2_checked box27501_3_gram3_checked

private def box27501_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_3_gram0_right.bind (run row27501Orientation.signs 9 0x946096409610917590659174607276407130))).map Grid.toRows)
private def box27501_3_gram6_run0 : Option (Grid 12) := box27501_3_gram6_run0Rows.map Grid.ofRows
private theorem box27501_3_gram6_run0_eq : (box27501_3_gram0_right.bind (run row27501Orientation.signs 9 0x946096409610917590659174607276407130)) = box27501_3_gram6_run0 := by decide +kernel

private theorem box27501_3_gram6_run : box27501_3_gram0_right.bind (run row27501Orientation.signs 9 0x946096409610917590659174607276407130) = box27501_3_gram6_run0 :=
  box27501_3_gram6_run0_eq

def box27501_3_gram6 : Tree 12 := .close 9 0x946096409610917590659174607276407130
private theorem box27501_3_gram6_checked : box27501_3_gram6.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27501_3_gram6_run (by decide +kernel)

def box27501_3_gram0 : Tree 12 := .split 29 0x609492537062965050616051762165215021321071b8a6b5b265b1652165609465219650609521656051652150217395b3759275216565212150 0 7 (92369254408904) box27501_3_gram1 box27501_3_gram6
private theorem box27501_3_gram0_checked : box27501_3_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_3_start = true :=
  Tree.checkToFrom_split_eq box27501_3_gram0_run box27501_3_gram0_left_eq box27501_3_gram0_right_eq box27501_3_gram1_checked box27501_3_gram6_checked

def box27501_3 : CoherenceTree 12 := .box box27501_3_gram0

theorem box27501_3_checked : box27501_3.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27501_3_gram0)
    box27501_3_start_eq box27501_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
