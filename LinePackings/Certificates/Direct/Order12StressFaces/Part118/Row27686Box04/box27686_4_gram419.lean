module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram419_run : box27686_4_gram409_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram409_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram409_right

private def box27686_4_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram409_right 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram419_left : Option (Grid 12) := box27686_4_gram419_leftRows.map Grid.ofRows
private theorem box27686_4_gram419_left_eq : splitChild? row27686Orientation.signs box27686_4_gram409_right 0 0 3 7 (35262457621391) false = box27686_4_gram419_left := by decide +kernel

private def box27686_4_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram409_right 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram419_right : Option (Grid 12) := box27686_4_gram419_rightRows.map Grid.ofRows
private theorem box27686_4_gram419_right_eq : splitChild? row27686Orientation.signs box27686_4_gram409_right 0 0 3 7 (35262457621391) true = box27686_4_gram419_right := by decide +kernel

private def box27686_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram419_left.bind (run row27686Orientation.signs 14 0xa2732173703221303210217321303210217332102173213032102173))).map Grid.toRows)
private def box27686_4_gram420_run0 : Option (Grid 12) := box27686_4_gram420_run0Rows.map Grid.ofRows
private theorem box27686_4_gram420_run0_eq : (box27686_4_gram419_left.bind (run row27686Orientation.signs 14 0xa2732173703221303210217321303210217332102173213032102173)) = box27686_4_gram420_run0 := by decide +kernel

private theorem box27686_4_gram420_run : box27686_4_gram419_left.bind (run row27686Orientation.signs 14 0xa2732173703221303210217321303210217332102173213032102173) = box27686_4_gram420_run0 :=
  box27686_4_gram420_run0_eq

private def box27686_4_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram420_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram420_left : Option (Grid 12) := box27686_4_gram420_leftRows.map Grid.ofRows
private theorem box27686_4_gram420_left_eq : splitChild? row27686Orientation.signs box27686_4_gram420_run0 0 0 1 10 (86612758542120) false = box27686_4_gram420_left := by decide +kernel

private def box27686_4_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram420_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram420_right : Option (Grid 12) := box27686_4_gram420_rightRows.map Grid.ofRows
private theorem box27686_4_gram420_right_eq : splitChild? row27686Orientation.signs box27686_4_gram420_run0 0 0 1 10 (86612758542120) true = box27686_4_gram420_right := by decide +kernel

private def box27686_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram420_left.bind (run row27686Orientation.signs 25 0x9174978391809830807387a1817387a1817387a1321081736372713287a175a170312130321081732173713287a121303210))).map Grid.toRows)
private def box27686_4_gram421_run0 : Option (Grid 12) := box27686_4_gram421_run0Rows.map Grid.ofRows
private theorem box27686_4_gram421_run0_eq : (box27686_4_gram420_left.bind (run row27686Orientation.signs 25 0x9174978391809830807387a1817387a1817387a1321081736372713287a175a170312130321081732173713287a121303210)) = box27686_4_gram421_run0 := by decide +kernel

private theorem box27686_4_gram421_run : box27686_4_gram420_left.bind (run row27686Orientation.signs 25 0x9174978391809830807387a1817387a1817387a1321081736372713287a175a170312130321081732173713287a121303210) = box27686_4_gram421_run0 :=
  box27686_4_gram421_run0_eq

private def box27686_4_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram421_run0 0 0 1 7 (-42091465871410) false).map Grid.toRows)
private def box27686_4_gram421_left : Option (Grid 12) := box27686_4_gram421_leftRows.map Grid.ofRows
private theorem box27686_4_gram421_left_eq : splitChild? row27686Orientation.signs box27686_4_gram421_run0 0 0 1 7 (-42091465871410) false = box27686_4_gram421_left := by decide +kernel

private def box27686_4_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram421_run0 0 0 1 7 (-42091465871410) true).map Grid.toRows)
private def box27686_4_gram421_right : Option (Grid 12) := box27686_4_gram421_rightRows.map Grid.ofRows
private theorem box27686_4_gram421_right_eq : splitChild? row27686Orientation.signs box27686_4_gram421_run0 0 0 1 7 (-42091465871410) true = box27686_4_gram421_right := by decide +kernel

private def box27686_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram421_left.bind (run row27686Orientation.signs 32 0xa961a651a6219180961061a996b886a5a68580949084a9749874917497838573a65386536352615287a1a981a481a971857184715371974184909180981084a791749783527381738073607287a175a19871a471a3715371a27197417031))).map Grid.toRows)
private def box27686_4_gram422_run0 : Option (Grid 12) := box27686_4_gram422_run0Rows.map Grid.ofRows
private theorem box27686_4_gram422_run0_eq : (box27686_4_gram421_left.bind (run row27686Orientation.signs 32 0xa961a651a6219180961061a996b886a5a68580949084a9749874917497838573a65386536352615287a1a981a481a971857184715371974184909180981084a791749783527381738073607287a175a19871a471a3715371a27197417031)) = box27686_4_gram422_run0 := by decide +kernel

private def box27686_4_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram422_run0.bind (run row27686Orientation.signs 15 0xa961a651a6219180961061a996b886a5a68580949084a974987491749783))).map Grid.toRows)
private def box27686_4_gram422_run32 : Option (Grid 12) := box27686_4_gram422_run32Rows.map Grid.ofRows
private theorem box27686_4_gram422_run32_eq : (box27686_4_gram422_run0.bind (run row27686Orientation.signs 15 0xa961a651a6219180961061a996b886a5a68580949084a974987491749783)) = box27686_4_gram422_run32 := by decide +kernel

private theorem box27686_4_gram422_run : box27686_4_gram421_left.bind (run row27686Orientation.signs 47 0xa961a651a6219180961061a996b886a5a68580949084a9749874917497838573a65386536352615287a1a981a481a971857184715371974184909180981084a791749783527381738073607287a175a19871a471a3715371a27197417031) = box27686_4_gram422_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa961a651a6219180961061a996b886a5a68580949084a9749874917497838573a65386536352615287a1a981a481a971857184715371974184909180981084a791749783527381738073607287a175a19871a471a3715371a27197417031 box27686_4_gram422_run0_eq (box27686_4_gram422_run32_eq)

def box27686_4_gram422 : Tree 12 := .close 47 0xa961a651a6219180961061a996b886a5a68580949084a9749874917497838573a65386536352615287a1a981a481a971857184715371974184909180981084a791749783527381738073607287a175a19871a471a3715371a27197417031
private theorem box27686_4_gram422_checked : box27686_4_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram422_run (by decide +kernel)

private def box27686_4_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram421_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1))).map Grid.toRows)
private def box27686_4_gram423_run0 : Option (Grid 12) := box27686_4_gram423_run0Rows.map Grid.ofRows
private theorem box27686_4_gram423_run0_eq : (box27686_4_gram421_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1)) = box27686_4_gram423_run0 := by decide +kernel

private theorem box27686_4_gram423_run : box27686_4_gram421_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1) = box27686_4_gram423_run0 :=
  box27686_4_gram423_run0_eq

def box27686_4_gram423 : Tree 12 := .close 12 0x21655273618275a1827186212130321082738173217387a1
private theorem box27686_4_gram423_checked : box27686_4_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram423_run (by decide +kernel)

def box27686_4_gram421 : Tree 12 := .split 25 0x9174978391809830807387a1817387a1817387a1321081736372713287a175a170312130321081732173713287a121303210 1 7 (-42091465871410) box27686_4_gram422 box27686_4_gram423
private theorem box27686_4_gram421_checked : box27686_4_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram421_run box27686_4_gram421_left_eq box27686_4_gram421_right_eq box27686_4_gram422_checked box27686_4_gram423_checked

private def box27686_4_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram420_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a1817387a152738173713287a175a153712130321087a321736372713275a1a37121303210))).map Grid.toRows)
private def box27686_4_gram424_run0 : Option (Grid 12) := box27686_4_gram424_run0Rows.map Grid.ofRows
private theorem box27686_4_gram424_run0_eq : (box27686_4_gram420_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a1817387a152738173713287a175a153712130321087a321736372713275a1a37121303210)) = box27686_4_gram424_run0 := by decide +kernel

private theorem box27686_4_gram424_run : box27686_4_gram420_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a1817387a152738173713287a175a153712130321087a321736372713275a1a37121303210) = box27686_4_gram424_run0 :=
  box27686_4_gram424_run0_eq

private def box27686_4_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram424_run0 0 0 1 7 (-42091465871410) false).map Grid.toRows)
private def box27686_4_gram424_left : Option (Grid 12) := box27686_4_gram424_leftRows.map Grid.ofRows
private theorem box27686_4_gram424_left_eq : splitChild? row27686Orientation.signs box27686_4_gram424_run0 0 0 1 7 (-42091465871410) false = box27686_4_gram424_left := by decide +kernel

private def box27686_4_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram424_run0 0 0 1 7 (-42091465871410) true).map Grid.toRows)
private def box27686_4_gram424_right : Option (Grid 12) := box27686_4_gram424_rightRows.map Grid.ofRows
private theorem box27686_4_gram424_right_eq : splitChild? row27686Orientation.signs box27686_4_gram424_run0 0 0 1 7 (-42091465871410) true = box27686_4_gram424_right := by decide +kernel

private def box27686_4_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram424_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a197314031a6218621984061a5917484939783827381738073843287a143714231a621984084a743a761a5a273827381738073a653635287a1a4718471a3715371))).map Grid.toRows)
private def box27686_4_gram425_run0 : Option (Grid 12) := box27686_4_gram425_run0Rows.map Grid.ofRows
private theorem box27686_4_gram425_run0_eq : (box27686_4_gram424_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a197314031a6218621984061a5917484939783827381738073843287a143714231a621984084a743a761a5a273827381738073a653635287a1a4718471a3715371)) = box27686_4_gram425_run0 := by decide +kernel

private def box27686_4_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram425_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a1))).map Grid.toRows)
private def box27686_4_gram425_run32 : Option (Grid 12) := box27686_4_gram425_run32Rows.map Grid.ofRows
private theorem box27686_4_gram425_run32_eq : (box27686_4_gram425_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a1)) = box27686_4_gram425_run32 := by decide +kernel

private theorem box27686_4_gram425_run : box27686_4_gram424_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a197314031a6218621984061a5917484939783827381738073843287a143714231a621984084a743a761a5a273827381738073a653635287a1a4718471a3715371) = box27686_4_gram425_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a197314031a6218621984061a5917484939783827381738073843287a143714231a621984084a743a761a5a273827381738073a653635287a1a4718471a3715371 box27686_4_gram425_run0_eq (box27686_4_gram425_run32_eq)

def box27686_4_gram425 : Tree 12 := .close 53 0x63b996b8b39898b696a1a981a9719731a621862163219840914096b861a591748493a983978387a184a197314031a6218621984061a5917484939783827381738073843287a143714231a621984084a743a761a5a273827381738073a653635287a1a4718471a3715371
private theorem box27686_4_gram425_checked : box27686_4_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram425_run (by decide +kernel)

private def box27686_4_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram424_right.bind (run row27686Orientation.signs 32 0x216363826182637276818671827182618621762173212130321061a5827381732173713287a1a621732121307120321061a5a27381732173a6536352703287a1a371537132717031))).map Grid.toRows)
private def box27686_4_gram426_run0 : Option (Grid 12) := box27686_4_gram426_run0Rows.map Grid.ofRows
private theorem box27686_4_gram426_run0_eq : (box27686_4_gram424_right.bind (run row27686Orientation.signs 32 0x216363826182637276818671827182618621762173212130321061a5827381732173713287a1a621732121307120321061a5a27381732173a6536352703287a1a371537132717031)) = box27686_4_gram426_run0 := by decide +kernel

private def box27686_4_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram426_run0.bind (run row27686Orientation.signs 4 0x2163638261826372))).map Grid.toRows)
private def box27686_4_gram426_run32 : Option (Grid 12) := box27686_4_gram426_run32Rows.map Grid.ofRows
private theorem box27686_4_gram426_run32_eq : (box27686_4_gram426_run0.bind (run row27686Orientation.signs 4 0x2163638261826372)) = box27686_4_gram426_run32 := by decide +kernel

private theorem box27686_4_gram426_run : box27686_4_gram424_right.bind (run row27686Orientation.signs 36 0x216363826182637276818671827182618621762173212130321061a5827381732173713287a1a621732121307120321061a5a27381732173a6536352703287a1a371537132717031) = box27686_4_gram426_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x216363826182637276818671827182618621762173212130321061a5827381732173713287a1a621732121307120321061a5a27381732173a6536352703287a1a371537132717031 box27686_4_gram426_run0_eq (box27686_4_gram426_run32_eq)

def box27686_4_gram426 : Tree 12 := .close 36 0x216363826182637276818671827182618621762173212130321061a5827381732173713287a1a621732121307120321061a5a27381732173a6536352703287a1a371537132717031
private theorem box27686_4_gram426_checked : box27686_4_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram426_run (by decide +kernel)

def box27686_4_gram424 : Tree 12 := .split 24 0x817387a1817387a1817387a1817387a152738173713287a175a153712130321087a321736372713275a1a37121303210 1 7 (-42091465871410) box27686_4_gram425 box27686_4_gram426
private theorem box27686_4_gram424_checked : box27686_4_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram424_run box27686_4_gram424_left_eq box27686_4_gram424_right_eq box27686_4_gram425_checked box27686_4_gram426_checked

def box27686_4_gram420 : Tree 12 := .split 14 0xa2732173703221303210217321303210217332102173213032102173 1 10 (86612758542120) box27686_4_gram421 box27686_4_gram424
private theorem box27686_4_gram420_checked : box27686_4_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram419_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram420_run box27686_4_gram420_left_eq box27686_4_gram420_right_eq box27686_4_gram421_checked box27686_4_gram424_checked

private def box27686_4_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram419_right.bind (run row27686Orientation.signs 4 0xa2732173a3713270))).map Grid.toRows)
private def box27686_4_gram427_run0 : Option (Grid 12) := box27686_4_gram427_run0Rows.map Grid.ofRows
private theorem box27686_4_gram427_run0_eq : (box27686_4_gram419_right.bind (run row27686Orientation.signs 4 0xa2732173a3713270)) = box27686_4_gram427_run0 := by decide +kernel

private theorem box27686_4_gram427_run : box27686_4_gram419_right.bind (run row27686Orientation.signs 4 0xa2732173a3713270) = box27686_4_gram427_run0 :=
  box27686_4_gram427_run0_eq

private def box27686_4_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram427_run0 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram427_left : Option (Grid 12) := box27686_4_gram427_leftRows.map Grid.ofRows
private theorem box27686_4_gram427_left_eq : splitChild? row27686Orientation.signs box27686_4_gram427_run0 0 0 1 7 (-39373272796631) false = box27686_4_gram427_left := by decide +kernel

private def box27686_4_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram427_run0 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram427_right : Option (Grid 12) := box27686_4_gram427_rightRows.map Grid.ofRows
private theorem box27686_4_gram427_right_eq : splitChild? row27686Orientation.signs box27686_4_gram427_run0 0 0 1 7 (-39373272796631) true = box27686_4_gram427_right := by decide +kernel

private def box27686_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram427_left.bind (run row27686Orientation.signs 13 0x2130321021732130321021733210217384714371703121303210))).map Grid.toRows)
private def box27686_4_gram428_run0 : Option (Grid 12) := box27686_4_gram428_run0Rows.map Grid.ofRows
private theorem box27686_4_gram428_run0_eq : (box27686_4_gram427_left.bind (run row27686Orientation.signs 13 0x2130321021732130321021733210217384714371703121303210)) = box27686_4_gram428_run0 := by decide +kernel

private theorem box27686_4_gram428_run : box27686_4_gram427_left.bind (run row27686Orientation.signs 13 0x2130321021732130321021733210217384714371703121303210) = box27686_4_gram428_run0 :=
  box27686_4_gram428_run0_eq

private def box27686_4_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram428_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram428_left : Option (Grid 12) := box27686_4_gram428_leftRows.map Grid.ofRows
private theorem box27686_4_gram428_left_eq : splitChild? row27686Orientation.signs box27686_4_gram428_run0 0 0 1 10 (86612758542120) false = box27686_4_gram428_left := by decide +kernel

private def box27686_4_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram428_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram428_right : Option (Grid 12) := box27686_4_gram428_rightRows.map Grid.ofRows
private theorem box27686_4_gram428_right_eq : splitChild? row27686Orientation.signs box27686_4_gram428_run0 0 0 1 10 (86612758542120) true = box27686_4_gram428_right := by decide +kernel

private def box27686_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram428_left.bind (run row27686Orientation.signs 32 0x71949784917387a1978184718490981071949174819397839173807387a19031403198109174819397839173439180919180981091749783807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_4_gram429_run0 : Option (Grid 12) := box27686_4_gram429_run0Rows.map Grid.ofRows
private theorem box27686_4_gram429_run0_eq : (box27686_4_gram428_left.bind (run row27686Orientation.signs 32 0x71949784917387a1978184718490981071949174819397839173807387a19031403198109174819397839173439180919180981091749783807387a1984084a78173807387a1a471)) = box27686_4_gram429_run0 := by decide +kernel

private def box27686_4_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram429_run0.bind (run row27686Orientation.signs 4 0x71949784917387a1))).map Grid.toRows)
private def box27686_4_gram429_run32 : Option (Grid 12) := box27686_4_gram429_run32Rows.map Grid.ofRows
private theorem box27686_4_gram429_run32_eq : (box27686_4_gram429_run0.bind (run row27686Orientation.signs 4 0x71949784917387a1)) = box27686_4_gram429_run32 := by decide +kernel

private theorem box27686_4_gram429_run : box27686_4_gram428_left.bind (run row27686Orientation.signs 36 0x71949784917387a1978184718490981071949174819397839173807387a19031403198109174819397839173439180919180981091749783807387a1984084a78173807387a1a471) = box27686_4_gram429_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x71949784917387a1978184718490981071949174819397839173807387a19031403198109174819397839173439180919180981091749783807387a1984084a78173807387a1a471 box27686_4_gram429_run0_eq (box27686_4_gram429_run32_eq)

def box27686_4_gram429 : Tree 12 := .close 36 0x71949784917387a1978184718490981071949174819397839173807387a19031403198109174819397839173439180919180981091749783807387a1984084a78173807387a1a471
private theorem box27686_4_gram429_checked : box27686_4_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram428_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram429_run (by decide +kernel)

private def box27686_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram428_right.bind (run row27686Orientation.signs 12 0x98404031849384734371983043a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram430_run0 : Option (Grid 12) := box27686_4_gram430_run0Rows.map Grid.ofRows
private theorem box27686_4_gram430_run0_eq : (box27686_4_gram428_right.bind (run row27686Orientation.signs 12 0x98404031849384734371983043a7807387a175a1a471a371)) = box27686_4_gram430_run0 := by decide +kernel

private theorem box27686_4_gram430_run : box27686_4_gram428_right.bind (run row27686Orientation.signs 12 0x98404031849384734371983043a7807387a175a1a471a371) = box27686_4_gram430_run0 :=
  box27686_4_gram430_run0_eq

private def box27686_4_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram430_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram430_left : Option (Grid 12) := box27686_4_gram430_leftRows.map Grid.ofRows
private theorem box27686_4_gram430_left_eq : splitChild? row27686Orientation.signs box27686_4_gram430_run0 0 0 3 7 (47365958713137) false = box27686_4_gram430_left := by decide +kernel

private def box27686_4_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram430_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram430_right : Option (Grid 12) := box27686_4_gram430_rightRows.map Grid.ofRows
private theorem box27686_4_gram430_right_eq : splitChild? row27686Orientation.signs box27686_4_gram430_run0 0 0 3 7 (47365958713137) true = box27686_4_gram430_right := by decide +kernel

private def box27686_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram430_left.bind (run row27686Orientation.signs 32 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a1809187419031849021309810321091748193978384735273917321738073703287a180919140213098103210917497838173217380736372703287a19840213032108493847381732173a37153714371))).map Grid.toRows)
private def box27686_4_gram431_run0 : Option (Grid 12) := box27686_4_gram431_run0Rows.map Grid.ofRows
private theorem box27686_4_gram431_run0_eq : (box27686_4_gram430_left.bind (run row27686Orientation.signs 32 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a1809187419031849021309810321091748193978384735273917321738073703287a180919140213098103210917497838173217380736372703287a19840213032108493847381732173a37153714371)) = box27686_4_gram431_run0 := by decide +kernel

private def box27686_4_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram431_run0.bind (run row27686Orientation.signs 32 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a180918741903184902130981032109174))).map Grid.toRows)
private def box27686_4_gram431_run32 : Option (Grid 12) := box27686_4_gram431_run32Rows.map Grid.ofRows
private theorem box27686_4_gram431_run32_eq : (box27686_4_gram431_run0.bind (run row27686Orientation.signs 32 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a180918741903184902130981032109174)) = box27686_4_gram431_run32 := by decide +kernel

private def box27686_4_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram431_run32.bind (run row27686Orientation.signs 21 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a481))).map Grid.toRows)
private def box27686_4_gram431_run64 : Option (Grid 12) := box27686_4_gram431_run64Rows.map Grid.ofRows
private theorem box27686_4_gram431_run64_eq : (box27686_4_gram431_run32.bind (run row27686Orientation.signs 21 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a481)) = box27686_4_gram431_run64 := by decide +kernel

private theorem box27686_4_gram431_run : box27686_4_gram430_left.bind (run row27686Orientation.signs 85 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a1809187419031849021309810321091748193978384735273917321738073703287a180919140213098103210917497838173217380736372703287a19840213032108493847381732173a37153714371) = box27686_4_gram431_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a1809187419031849021309810321091748193978384735273917321738073703287a180919140213098103210917497838173217380736372703287a19840213032108493847381732173a37153714371 box27686_4_gram431_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a180918741903184902130981032109174 box27686_4_gram431_run32_eq (box27686_4_gram431_run64_eq))

def box27686_4_gram431 : Tree 12 := .close 85 0x7362769176519731321063b961a996b8b39861a5a6857194a9749174978385739173217387a1a981a48187419731a62186218490823021309810321061a5a974917481939783a2738273917321738073a6536352703287a184a1809187419031849021309810321091748193978384735273917321738073703287a180919140213098103210917497838173217380736372703287a19840213032108493847381732173a37153714371
private theorem box27686_4_gram431_checked : box27686_4_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram431_run (by decide +kernel)

private def box27686_4_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram430_right.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b79471949174819397839173807387a1819397838473917387a18091903198109174819397839173807387a19810917497838173807387a140319810917497838173807343717031))).map Grid.toRows)
private def box27686_4_gram432_run0 : Option (Grid 12) := box27686_4_gram432_run0Rows.map Grid.ofRows
private theorem box27686_4_gram432_run0_eq : (box27686_4_gram430_right.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b79471949174819397839173807387a1819397838473917387a18091903198109174819397839173807387a19810917497838173807387a140319810917497838173807343717031)) = box27686_4_gram432_run0 := by decide +kernel

private def box27686_4_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram432_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b794719491748193))).map Grid.toRows)
private def box27686_4_gram432_run32 : Option (Grid 12) := box27686_4_gram432_run32Rows.map Grid.ofRows
private theorem box27686_4_gram432_run32_eq : (box27686_4_gram432_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b794719491748193)) = box27686_4_gram432_run32 := by decide +kernel

private def box27686_4_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram432_run32.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_4_gram432_run64 : Option (Grid 12) := box27686_4_gram432_run64Rows.map Grid.ofRows
private theorem box27686_4_gram432_run64_eq : (box27686_4_gram432_run32.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_4_gram432_run64 := by decide +kernel

private theorem box27686_4_gram432_run : box27686_4_gram430_right.bind (run row27686Orientation.signs 65 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b79471949174819397839173807387a1819397838473917387a18091903198109174819397839173807387a19810917497838173807387a140319810917497838173807343717031) = box27686_4_gram432_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b79471949174819397839173807387a1819397838473917387a18091903198109174819397839173807387a19810917497838173807387a140319810917497838173807343717031 box27686_4_gram432_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b794719491748193 box27686_4_gram432_run32_eq (box27686_4_gram432_run64_eq))

def box27686_4_gram432 : Tree 12 := .close 65 0x52b6b573b273527375a1b78153718741849098103210b398b1987194b184b1938193978391732173807387a1809184718741903184909810b398b79471949174819397839173807387a1819397838473917387a18091903198109174819397839173807387a19810917497838173807387a140319810917497838173807343717031
private theorem box27686_4_gram432_checked : box27686_4_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram432_run (by decide +kernel)

def box27686_4_gram430 : Tree 12 := .split 12 0x98404031849384734371983043a7807387a175a1a471a371 3 7 (47365958713137) box27686_4_gram431 box27686_4_gram432
private theorem box27686_4_gram430_checked : box27686_4_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram428_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram430_run box27686_4_gram430_left_eq box27686_4_gram430_right_eq box27686_4_gram431_checked box27686_4_gram432_checked

def box27686_4_gram428 : Tree 12 := .split 13 0x2130321021732130321021733210217384714371703121303210 1 10 (86612758542120) box27686_4_gram429 box27686_4_gram430
private theorem box27686_4_gram428_checked : box27686_4_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram427_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram428_run box27686_4_gram428_left_eq box27686_4_gram428_right_eq box27686_4_gram429_checked box27686_4_gram430_checked

private def box27686_4_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram427_right.bind (run row27686Orientation.signs 14 0x321021303210213032102173537121303210217375a1703121303210))).map Grid.toRows)
private def box27686_4_gram433_run0 : Option (Grid 12) := box27686_4_gram433_run0Rows.map Grid.ofRows
private theorem box27686_4_gram433_run0_eq : (box27686_4_gram427_right.bind (run row27686Orientation.signs 14 0x321021303210213032102173537121303210217375a1703121303210)) = box27686_4_gram433_run0 := by decide +kernel

private theorem box27686_4_gram433_run : box27686_4_gram427_right.bind (run row27686Orientation.signs 14 0x321021303210213032102173537121303210217375a1703121303210) = box27686_4_gram433_run0 :=
  box27686_4_gram433_run0_eq

private def box27686_4_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram433_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram433_left : Option (Grid 12) := box27686_4_gram433_leftRows.map Grid.ofRows
private theorem box27686_4_gram433_left_eq : splitChild? row27686Orientation.signs box27686_4_gram433_run0 0 0 1 10 (86612758542120) false = box27686_4_gram433_left := by decide +kernel

private def box27686_4_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram433_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram433_right : Option (Grid 12) := box27686_4_gram433_rightRows.map Grid.ofRows
private theorem box27686_4_gram433_right_eq : splitChild? row27686Orientation.signs box27686_4_gram433_run0 0 0 1 10 (86612758542120) true = box27686_4_gram433_right := by decide +kernel

private def box27686_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram433_left.bind (run row27686Orientation.signs 32 0x7362768163876175763287a1862163a861a5a685857381737653635287a18571a621862186a561a58573827352738173a653635287a15371632052738173607287a175a1a371a271))).map Grid.toRows)
private def box27686_4_gram434_run0 : Option (Grid 12) := box27686_4_gram434_run0Rows.map Grid.ofRows
private theorem box27686_4_gram434_run0_eq : (box27686_4_gram433_left.bind (run row27686Orientation.signs 32 0x7362768163876175763287a1862163a861a5a685857381737653635287a18571a621862186a561a58573827352738173a653635287a15371632052738173607287a175a1a371a271)) = box27686_4_gram434_run0 := by decide +kernel

private def box27686_4_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram434_run0.bind (run row27686Orientation.signs 4 0x7362768163876175))).map Grid.toRows)
private def box27686_4_gram434_run32 : Option (Grid 12) := box27686_4_gram434_run32Rows.map Grid.ofRows
private theorem box27686_4_gram434_run32_eq : (box27686_4_gram434_run0.bind (run row27686Orientation.signs 4 0x7362768163876175)) = box27686_4_gram434_run32 := by decide +kernel

private theorem box27686_4_gram434_run : box27686_4_gram433_left.bind (run row27686Orientation.signs 36 0x7362768163876175763287a1862163a861a5a685857381737653635287a18571a621862186a561a58573827352738173a653635287a15371632052738173607287a175a1a371a271) = box27686_4_gram434_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7362768163876175763287a1862163a861a5a685857381737653635287a18571a621862186a561a58573827352738173a653635287a15371632052738173607287a175a1a371a271 box27686_4_gram434_run0_eq (box27686_4_gram434_run32_eq)

def box27686_4_gram434 : Tree 12 := .close 36 0x7362768163876175763287a1862163a861a5a685857381737653635287a18571a621862186a561a58573827352738173a653635287a15371632052738173607287a175a1a371a271
private theorem box27686_4_gram434_checked : box27686_4_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram434_run (by decide +kernel)

private def box27686_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram433_right.bind (run row27686Orientation.signs 32 0x2186617521656182867182617621618761758273817387a18671762161a5817376a287a1a62161a58173a653635287a1632052738173607287a175a1a371a271))).map Grid.toRows)
private def box27686_4_gram435_run0 : Option (Grid 12) := box27686_4_gram435_run0Rows.map Grid.ofRows
private theorem box27686_4_gram435_run0_eq : (box27686_4_gram433_right.bind (run row27686Orientation.signs 32 0x2186617521656182867182617621618761758273817387a18671762161a5817376a287a1a62161a58173a653635287a1632052738173607287a175a1a371a271)) = box27686_4_gram435_run0 := by decide +kernel

private theorem box27686_4_gram435_run : box27686_4_gram433_right.bind (run row27686Orientation.signs 32 0x2186617521656182867182617621618761758273817387a18671762161a5817376a287a1a62161a58173a653635287a1632052738173607287a175a1a371a271) = box27686_4_gram435_run0 :=
  box27686_4_gram435_run0_eq

def box27686_4_gram435 : Tree 12 := .close 32 0x2186617521656182867182617621618761758273817387a18671762161a5817376a287a1a62161a58173a653635287a1632052738173607287a175a1a371a271
private theorem box27686_4_gram435_checked : box27686_4_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram435_run (by decide +kernel)

def box27686_4_gram433 : Tree 12 := .split 14 0x321021303210213032102173537121303210217375a1703121303210 1 10 (86612758542120) box27686_4_gram434 box27686_4_gram435
private theorem box27686_4_gram433_checked : box27686_4_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram433_run box27686_4_gram433_left_eq box27686_4_gram433_right_eq box27686_4_gram434_checked box27686_4_gram435_checked

def box27686_4_gram427 : Tree 12 := .split 4 0xa2732173a3713270 1 7 (-39373272796631) box27686_4_gram428 box27686_4_gram433
private theorem box27686_4_gram427_checked : box27686_4_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram419_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram427_run box27686_4_gram427_left_eq box27686_4_gram427_right_eq box27686_4_gram428_checked box27686_4_gram433_checked

def box27686_4_gram419 : Tree 12 := .split 0 0x0 3 7 (35262457621391) box27686_4_gram420 box27686_4_gram427
theorem box27686_4_gram419_checked : box27686_4_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram419_run box27686_4_gram419_left_eq box27686_4_gram419_right_eq box27686_4_gram420_checked box27686_4_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
