module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

/-! # Gram checks for row 23817 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram11_right.bind (run row23817Orientation.signs 10 0x6152713254612130321061522130321021303210))).map Grid.toRows)
private def box23817_9_gram29_run0 : Option (Grid 12) := box23817_9_gram29_run0Rows.map Grid.ofRows
private theorem box23817_9_gram29_run0_eq : (box23817_9_gram11_right.bind (run row23817Orientation.signs 10 0x6152713254612130321061522130321021303210)) = box23817_9_gram29_run0 := by decide +kernel

private theorem box23817_9_gram29_run : box23817_9_gram11_right.bind (run row23817Orientation.signs 10 0x6152713254612130321061522130321021303210) = box23817_9_gram29_run0 :=
  box23817_9_gram29_run0_eq

private def box23817_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram29_run0 0 0 0 7 (152242769361662) false).map Grid.toRows)
private def box23817_9_gram29_left : Option (Grid 12) := box23817_9_gram29_leftRows.map Grid.ofRows
private theorem box23817_9_gram29_left_eq : splitChild? row23817Orientation.signs box23817_9_gram29_run0 0 0 0 7 (152242769361662) false = box23817_9_gram29_left := by decide +kernel

private def box23817_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram29_run0 0 0 0 7 (152242769361662) true).map Grid.toRows)
private def box23817_9_gram29_right : Option (Grid 12) := box23817_9_gram29_rightRows.map Grid.ofRows
private theorem box23817_9_gram29_right_eq : splitChild? row23817Orientation.signs box23817_9_gram29_run0 0 0 0 7 (152242769361662) true = box23817_9_gram29_right := by decide +kernel

private def box23817_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram29_left.bind (run row23817Orientation.signs 7 0xa176a641a0728132827176217120))).map Grid.toRows)
private def box23817_9_gram30_run0 : Option (Grid 12) := box23817_9_gram30_run0Rows.map Grid.ofRows
private theorem box23817_9_gram30_run0_eq : (box23817_9_gram29_left.bind (run row23817Orientation.signs 7 0xa176a641a0728132827176217120)) = box23817_9_gram30_run0 := by decide +kernel

private theorem box23817_9_gram30_run : box23817_9_gram29_left.bind (run row23817Orientation.signs 7 0xa176a641a0728132827176217120) = box23817_9_gram30_run0 :=
  box23817_9_gram30_run0_eq

private def box23817_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram30_run0 0 0 1 2 (94010632572382) false).map Grid.toRows)
private def box23817_9_gram30_left : Option (Grid 12) := box23817_9_gram30_leftRows.map Grid.ofRows
private theorem box23817_9_gram30_left_eq : splitChild? row23817Orientation.signs box23817_9_gram30_run0 0 0 1 2 (94010632572382) false = box23817_9_gram30_left := by decide +kernel

private def box23817_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram30_run0 0 0 1 2 (94010632572382) true).map Grid.toRows)
private def box23817_9_gram30_right : Option (Grid 12) := box23817_9_gram30_rightRows.map Grid.ofRows
private theorem box23817_9_gram30_right_eq : splitChild? row23817Orientation.signs box23817_9_gram30_run0 0 0 1 2 (94010632572382) true = box23817_9_gram30_right := by decide +kernel

private def box23817_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram30_left.bind (run row23817Orientation.signs 27 0xa096a076904394a0a690a096a0764321a690a076a6714261a641762164b0a176b06261526052713242514051a6417621502171203210))).map Grid.toRows)
private def box23817_9_gram31_run0 : Option (Grid 12) := box23817_9_gram31_run0Rows.map Grid.ofRows
private theorem box23817_9_gram31_run0_eq : (box23817_9_gram30_left.bind (run row23817Orientation.signs 27 0xa096a076904394a0a690a096a0764321a690a076a6714261a641762164b0a176b06261526052713242514051a6417621502171203210)) = box23817_9_gram31_run0 := by decide +kernel

private theorem box23817_9_gram31_run : box23817_9_gram30_left.bind (run row23817Orientation.signs 27 0xa096a076904394a0a690a096a0764321a690a076a6714261a641762164b0a176b06261526052713242514051a6417621502171203210) = box23817_9_gram31_run0 :=
  box23817_9_gram31_run0_eq

def box23817_9_gram31 : Tree 12 := .close 27 0xa096a076904394a0a690a096a0764321a690a076a6714261a641762164b0a176b06261526052713242514051a6417621502171203210
private theorem box23817_9_gram31_checked : box23817_9_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram31_run (by decide +kernel)

private def box23817_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram30_right.bind (run row23817Orientation.signs 32 0x20a7a287a896a296a096a0768273986392639853905363526052a671867153717031862176218521732153215021213071203210a69773858273975392536152763285327532813271325371827182317621732163215321213071203210))).map Grid.toRows)
private def box23817_9_gram32_run0 : Option (Grid 12) := box23817_9_gram32_run0Rows.map Grid.ofRows
private theorem box23817_9_gram32_run0_eq : (box23817_9_gram30_right.bind (run row23817Orientation.signs 32 0x20a7a287a896a296a096a0768273986392639853905363526052a671867153717031862176218521732153215021213071203210a69773858273975392536152763285327532813271325371827182317621732163215321213071203210)) = box23817_9_gram32_run0 := by decide +kernel

private def box23817_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram32_run0.bind (run row23817Orientation.signs 15 0x20a7a287a896a296a096a0768273986392639853905363526052a6718671))).map Grid.toRows)
private def box23817_9_gram32_run32 : Option (Grid 12) := box23817_9_gram32_run32Rows.map Grid.ofRows
private theorem box23817_9_gram32_run32_eq : (box23817_9_gram32_run0.bind (run row23817Orientation.signs 15 0x20a7a287a896a296a096a0768273986392639853905363526052a6718671)) = box23817_9_gram32_run32 := by decide +kernel

private theorem box23817_9_gram32_run : box23817_9_gram30_right.bind (run row23817Orientation.signs 47 0x20a7a287a896a296a096a0768273986392639853905363526052a671867153717031862176218521732153215021213071203210a69773858273975392536152763285327532813271325371827182317621732163215321213071203210) = box23817_9_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 15 0x20a7a287a896a296a096a0768273986392639853905363526052a671867153717031862176218521732153215021213071203210a69773858273975392536152763285327532813271325371827182317621732163215321213071203210 box23817_9_gram32_run0_eq (box23817_9_gram32_run32_eq)

def box23817_9_gram32 : Tree 12 := .close 47 0x20a7a287a896a296a096a0768273986392639853905363526052a671867153717031862176218521732153215021213071203210a69773858273975392536152763285327532813271325371827182317621732163215321213071203210
private theorem box23817_9_gram32_checked : box23817_9_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram32_run (by decide +kernel)

def box23817_9_gram30 : Tree 12 := .split 7 0xa176a641a0728132827176217120 1 2 (94010632572382) box23817_9_gram31 box23817_9_gram32
private theorem box23817_9_gram30_checked : box23817_9_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram30_run box23817_9_gram30_left_eq box23817_9_gram30_right_eq box23817_9_gram31_checked box23817_9_gram32_checked

private theorem box23817_9_gram33_run : box23817_9_gram29_right.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram29_right :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram29_right

private def box23817_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram29_right 0 0 1 2 (94010632572382) false).map Grid.toRows)
private def box23817_9_gram33_left : Option (Grid 12) := box23817_9_gram33_leftRows.map Grid.ofRows
private theorem box23817_9_gram33_left_eq : splitChild? row23817Orientation.signs box23817_9_gram29_right 0 0 1 2 (94010632572382) false = box23817_9_gram33_left := by decide +kernel

private def box23817_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram29_right 0 0 1 2 (94010632572382) true).map Grid.toRows)
private def box23817_9_gram33_right : Option (Grid 12) := box23817_9_gram33_rightRows.map Grid.ofRows
private theorem box23817_9_gram33_right_eq : splitChild? row23817Orientation.signs box23817_9_gram29_right 0 0 1 2 (94010632572382) true = box23817_9_gram33_right := by decide +kernel

private def box23817_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram33_left.bind (run row23817Orientation.signs 15 0xa6414321a1764261a6417621642164b0b062615260524251405150217120))).map Grid.toRows)
private def box23817_9_gram34_run0 : Option (Grid 12) := box23817_9_gram34_run0Rows.map Grid.ofRows
private theorem box23817_9_gram34_run0_eq : (box23817_9_gram33_left.bind (run row23817Orientation.signs 15 0xa6414321a1764261a6417621642164b0b062615260524251405150217120)) = box23817_9_gram34_run0 := by decide +kernel

private theorem box23817_9_gram34_run : box23817_9_gram33_left.bind (run row23817Orientation.signs 15 0xa6414321a1764261a6417621642164b0b062615260524251405150217120) = box23817_9_gram34_run0 :=
  box23817_9_gram34_run0_eq

private def box23817_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram34_run0 0 0 0 7 (161449348169358) false).map Grid.toRows)
private def box23817_9_gram34_left : Option (Grid 12) := box23817_9_gram34_leftRows.map Grid.ofRows
private theorem box23817_9_gram34_left_eq : splitChild? row23817Orientation.signs box23817_9_gram34_run0 0 0 0 7 (161449348169358) false = box23817_9_gram34_left := by decide +kernel

private def box23817_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram34_run0 0 0 0 7 (161449348169358) true).map Grid.toRows)
private def box23817_9_gram34_right : Option (Grid 12) := box23817_9_gram34_rightRows.map Grid.ofRows
private theorem box23817_9_gram34_right_eq : splitChild? row23817Orientation.signs box23817_9_gram34_run0 0 0 0 7 (161449348169358) true = box23817_9_gram34_right := by decide +kernel

private def box23817_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram34_left.bind (run row23817Orientation.signs 18 0xa064a061406164a0a690a0769043a061406194a064a0a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_9_gram35_run0 : Option (Grid 12) := box23817_9_gram35_run0Rows.map Grid.ofRows
private theorem box23817_9_gram35_run0_eq : (box23817_9_gram34_left.bind (run row23817Orientation.signs 18 0xa064a061406164a0a690a0769043a061406194a064a0a690a076a690a076a07176217120)) = box23817_9_gram35_run0 := by decide +kernel

private theorem box23817_9_gram35_run : box23817_9_gram34_left.bind (run row23817Orientation.signs 18 0xa064a061406164a0a690a0769043a061406194a064a0a690a076a690a076a07176217120) = box23817_9_gram35_run0 :=
  box23817_9_gram35_run0_eq

def box23817_9_gram35 : Tree 12 := .close 18 0xa064a061406164a0a690a0769043a061406194a064a0a690a076a690a076a07176217120
private theorem box23817_9_gram35_checked : box23817_9_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram35_run (by decide +kernel)

private def box23817_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram34_right.bind (run row23817Orientation.signs 30 0x906490434061432194a064a0a6909460a07690434261a061406194a064a0a690a640a176a0769043406194a064a0a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_9_gram36_run0 : Option (Grid 12) := box23817_9_gram36_run0Rows.map Grid.ofRows
private theorem box23817_9_gram36_run0_eq : (box23817_9_gram34_right.bind (run row23817Orientation.signs 30 0x906490434061432194a064a0a6909460a07690434261a061406194a064a0a690a640a176a0769043406194a064a0a690a076a690a076a07176217120)) = box23817_9_gram36_run0 := by decide +kernel

private theorem box23817_9_gram36_run : box23817_9_gram34_right.bind (run row23817Orientation.signs 30 0x906490434061432194a064a0a6909460a07690434261a061406194a064a0a690a640a176a0769043406194a064a0a690a076a690a076a07176217120) = box23817_9_gram36_run0 :=
  box23817_9_gram36_run0_eq

def box23817_9_gram36 : Tree 12 := .close 30 0x906490434061432194a064a0a6909460a07690434261a061406194a064a0a690a640a176a0769043406194a064a0a690a076a690a076a07176217120
private theorem box23817_9_gram36_checked : box23817_9_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram36_run (by decide +kernel)

def box23817_9_gram34 : Tree 12 := .split 15 0xa6414321a1764261a6417621642164b0b062615260524251405150217120 0 7 (161449348169358) box23817_9_gram35 box23817_9_gram36
private theorem box23817_9_gram34_checked : box23817_9_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram34_run box23817_9_gram34_left_eq box23817_9_gram34_right_eq box23817_9_gram35_checked box23817_9_gram36_checked

private def box23817_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram33_right.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a64185318231862176216421542173215321502164b021307120321073859253b162b06261526052b342b142813271328271426142518531823153215021213071203210))).map Grid.toRows)
private def box23817_9_gram37_run0 : Option (Grid 12) := box23817_9_gram37_run0Rows.map Grid.ofRows
private theorem box23817_9_gram37_run0_eq : (box23817_9_gram33_right.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a64185318231862176216421542173215321502164b021307120321073859253b162b06261526052b342b142813271328271426142518531823153215021213071203210)) = box23817_9_gram37_run0 := by decide +kernel

private def box23817_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram37_run0.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a6418531))).map Grid.toRows)
private def box23817_9_gram37_run32 : Option (Grid 12) := box23817_9_gram37_run32Rows.map Grid.ofRows
private theorem box23817_9_gram37_run32_eq : (box23817_9_gram37_run0.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a6418531)) = box23817_9_gram37_run32 := by decide +kernel

private def box23817_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram37_run32.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a031903176218521732153215021))).map Grid.toRows)
private def box23817_9_gram37_run64 : Option (Grid 12) := box23817_9_gram37_run64Rows.map Grid.ofRows
private theorem box23817_9_gram37_run64_eq : (box23817_9_gram37_run32.bind (run row23817Orientation.signs 32 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a031903176218521732153215021)) = box23817_9_gram37_run64 := by decide +kernel

private def box23817_9_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram37_run64.bind (run row23817Orientation.signs 17 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a690))).map Grid.toRows)
private def box23817_9_gram37_run96 : Option (Grid 12) := box23817_9_gram37_run96Rows.map Grid.ofRows
private theorem box23817_9_gram37_run96_eq : (box23817_9_gram37_run64.bind (run row23817Orientation.signs 17 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a690)) = box23817_9_gram37_run96 := by decide +kernel

private theorem box23817_9_gram37_run : box23817_9_gram33_right.bind (run row23817Orientation.signs 113 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a64185318231862176216421542173215321502164b021307120321073859253b162b06261526052b342b142813271328271426142518531823153215021213071203210) = box23817_9_gram37_run96 :=
  run_from_eq row23817Orientation.signs 32 81 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a64185318231862176216421542173215321502164b021307120321073859253b162b06261526052b342b142813271328271426142518531823153215021213071203210 box23817_9_gram37_run0_eq (run_from_eq row23817Orientation.signs 32 49 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a6418531 box23817_9_gram37_run32_eq (run_from_eq row23817Orientation.signs 32 17 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a031903176218521732153215021 box23817_9_gram37_run64_eq (box23817_9_gram37_run96_eq)))

def box23817_9_gram37 : Tree 12 := .close 113 0x9064649390434061432194a064a0a6904270946074a994a7a07697a464b094a0a6909460a64074a9b09894a7a076b963986398539753b382b36263526052753286718271b26180614061745142514051a6418231a03190317621852173215321502164b09460213071203210b098a1767385b083b963986391639853b382b182b3629162b062635261526052753281327132803286718271b26140614051a64185318231862176216421542173215321502164b021307120321073859253b162b06261526052b342b142813271328271426142518531823153215021213071203210
private theorem box23817_9_gram37_checked : box23817_9_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram37_run (by decide +kernel)

def box23817_9_gram33 : Tree 12 := .split 0 0x0 1 2 (94010632572382) box23817_9_gram34 box23817_9_gram37
private theorem box23817_9_gram33_checked : box23817_9_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram33_run box23817_9_gram33_left_eq box23817_9_gram33_right_eq box23817_9_gram34_checked box23817_9_gram37_checked

def box23817_9_gram29 : Tree 12 := .split 10 0x6152713254612130321061522130321021303210 0 7 (152242769361662) box23817_9_gram30 box23817_9_gram33
theorem box23817_9_gram29_checked : box23817_9_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram29_run box23817_9_gram29_left_eq box23817_9_gram29_right_eq box23817_9_gram30_checked box23817_9_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
