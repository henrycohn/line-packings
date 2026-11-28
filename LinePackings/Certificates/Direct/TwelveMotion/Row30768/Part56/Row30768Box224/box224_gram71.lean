module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

/-! # Motion replay on coherence interval 224
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box224_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351))).map Grid.toRows)
private def box224_gram71_run0 : Option (Grid 12) := box224_gram71_run0Rows.map Grid.ofRows
private theorem box224_gram71_run0_eq : (box224_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351)) = box224_gram71_run0 := by decide +kernel

private theorem box224_gram71_run : box224_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351) = box224_gram71_run0 :=
  box224_gram71_run0_eq

private def box224_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram71_run0 0 0 1 3 (49597417201592) false).map Grid.toRows)
private def box224_gram71_left : Option (Grid 12) := box224_gram71_leftRows.map Grid.ofRows
private theorem box224_gram71_left_eq : splitChild? (encodedSigns sides) box224_gram71_run0 0 0 1 3 (49597417201592) false = box224_gram71_left := by decide +kernel

private def box224_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram71_run0 0 0 1 3 (49597417201592) true).map Grid.toRows)
private def box224_gram71_right : Option (Grid 12) := box224_gram71_rightRows.map Grid.ofRows
private theorem box224_gram71_right_eq : splitChild? (encodedSigns sides) box224_gram71_run0 0 0 1 3 (49597417201592) true = box224_gram71_right := by decide +kernel

private def box224_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box224_gram72_run0 : Option (Grid 12) := box224_gram72_run0Rows.map Grid.ofRows
private theorem box224_gram72_run0_eq : (box224_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box224_gram72_run0 := by decide +kernel

private theorem box224_gram72_run : box224_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box224_gram72_run0 :=
  box224_gram72_run0_eq

def box224_gram72 : Tree 12 := .close 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box224_gram72_checked : box224_gram72.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram71_left = true :=
  Tree.checkToFrom_close_eq box224_gram72_run (by decide +kernel)

private def box224_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram71_right.bind (run (encodedSigns sides) 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351))).map Grid.toRows)
private def box224_gram73_run0 : Option (Grid 12) := box224_gram73_run0Rows.map Grid.ofRows
private theorem box224_gram73_run0_eq : (box224_gram71_right.bind (run (encodedSigns sides) 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351)) = box224_gram73_run0 := by decide +kernel

private theorem box224_gram73_run : box224_gram71_right.bind (run (encodedSigns sides) 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351) = box224_gram73_run0 :=
  box224_gram73_run0_eq

private def box224_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram73_run0 0 0 3 5 (-81819349126356) false).map Grid.toRows)
private def box224_gram73_left : Option (Grid 12) := box224_gram73_leftRows.map Grid.ofRows
private theorem box224_gram73_left_eq : splitChild? (encodedSigns sides) box224_gram73_run0 0 0 3 5 (-81819349126356) false = box224_gram73_left := by decide +kernel

private def box224_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram73_run0 0 0 3 5 (-81819349126356) true).map Grid.toRows)
private def box224_gram73_right : Option (Grid 12) := box224_gram73_rightRows.map Grid.ofRows
private theorem box224_gram73_right_eq : splitChild? (encodedSigns sides) box224_gram73_run0 0 0 3 5 (-81819349126356) true = box224_gram73_right := by decide +kernel

private def box224_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram73_left.bind (run (encodedSigns sides) 32 0xa18681957394a57471548793a1539451a731753191707394a57471547082638160819451a731873175317590a186819573a4a8939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box224_gram74_run0 : Option (Grid 12) := box224_gram74_run0Rows.map Grid.ofRows
private theorem box224_gram74_run0_eq : (box224_gram73_left.bind (run (encodedSigns sides) 32 0xa18681957394a57471548793a1539451a731753191707394a57471547082638160819451a731873175317590a186819573a4a8939083a9539853a15391538053a1434351)) = box224_gram74_run0 := by decide +kernel

private def box224_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram74_run0.bind (run (encodedSigns sides) 2 0xa1868195))).map Grid.toRows)
private def box224_gram74_run32 : Option (Grid 12) := box224_gram74_run32Rows.map Grid.ofRows
private theorem box224_gram74_run32_eq : (box224_gram74_run0.bind (run (encodedSigns sides) 2 0xa1868195)) = box224_gram74_run32 := by decide +kernel

private theorem box224_gram74_run : box224_gram73_left.bind (run (encodedSigns sides) 34 0xa18681957394a57471548793a1539451a731753191707394a57471547082638160819451a731873175317590a186819573a4a8939083a9539853a15391538053a1434351) = box224_gram74_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0xa18681957394a57471548793a1539451a731753191707394a57471547082638160819451a731873175317590a186819573a4a8939083a9539853a15391538053a1434351 box224_gram74_run0_eq (box224_gram74_run32_eq)

private def box224_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram74_run32 0 0 1 3 (60182115067266) false).map Grid.toRows)
private def box224_gram74_left : Option (Grid 12) := box224_gram74_leftRows.map Grid.ofRows
private theorem box224_gram74_left_eq : splitChild? (encodedSigns sides) box224_gram74_run32 0 0 1 3 (60182115067266) false = box224_gram74_left := by decide +kernel

private def box224_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box224_gram74_run32 0 0 1 3 (60182115067266) true).map Grid.toRows)
private def box224_gram74_right : Option (Grid 12) := box224_gram74_rightRows.map Grid.ofRows
private theorem box224_gram74_right_eq : splitChild? (encodedSigns sides) box224_gram74_run32 0 0 1 3 (60182115067266) true = box224_gram74_right := by decide +kernel

private def box224_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram74_left.bind (run (encodedSigns sides) 28 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310))).map Grid.toRows)
private def box224_gram75_run0 : Option (Grid 12) := box224_gram75_run0Rows.map Grid.ofRows
private theorem box224_gram75_run0_eq : (box224_gram74_left.bind (run (encodedSigns sides) 28 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310)) = box224_gram75_run0 := by decide +kernel

private theorem box224_gram75_run : box224_gram74_left.bind (run (encodedSigns sides) 28 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310) = box224_gram75_run0 :=
  box224_gram75_run0_eq

def box224_gram75 : Tree 12 := .close 28 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310
private theorem box224_gram75_checked : box224_gram75.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram74_left = true :=
  Tree.checkToFrom_close_eq box224_gram75_run (by decide +kernel)

private def box224_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram74_right.bind (run (encodedSigns sides) 32 0x43a643866385846563a46583867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a47394435164316310))).map Grid.toRows)
private def box224_gram76_run0 : Option (Grid 12) := box224_gram76_run0Rows.map Grid.ofRows
private theorem box224_gram76_run0_eq : (box224_gram74_right.bind (run (encodedSigns sides) 32 0x43a643866385846563a46583867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a47394435164316310)) = box224_gram76_run0 := by decide +kernel

private theorem box224_gram76_run : box224_gram74_right.bind (run (encodedSigns sides) 32 0x43a643866385846563a46583867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a47394435164316310) = box224_gram76_run0 :=
  box224_gram76_run0_eq

def box224_gram76 : Tree 12 := .close 32 0x43a643866385846563a46583867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a47394435164316310
private theorem box224_gram76_checked : box224_gram76.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram74_right = true :=
  Tree.checkToFrom_close_eq box224_gram76_run (by decide +kernel)

def box224_gram74 : Tree 12 := .split 34 0xa18681957394a57471548793a1539451a731753191707394a57471547082638160819451a731873175317590a186819573a4a8939083a9539853a15391538053a1434351 1 3 (60182115067266) box224_gram75 box224_gram76
private theorem box224_gram74_checked : box224_gram74.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram73_left = true :=
  Tree.checkToFrom_split_eq box224_gram74_run box224_gram74_left_eq box224_gram74_right_eq box224_gram75_checked box224_gram76_checked

private def box224_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram73_right.bind (run (encodedSigns sides) 32 0x43a6438686a563a563858465867287a164517631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590a18663a5819573a47394a5747154a7939083a95391538053a143435175316531))).map Grid.toRows)
private def box224_gram77_run0 : Option (Grid 12) := box224_gram77_run0Rows.map Grid.ofRows
private theorem box224_gram77_run0_eq : (box224_gram73_right.bind (run (encodedSigns sides) 32 0x43a6438686a563a563858465867287a164517631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590a18663a5819573a47394a5747154a7939083a95391538053a143435175316531)) = box224_gram77_run0 := by decide +kernel

private def box224_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram77_run0.bind (run (encodedSigns sides) 12 0x43a6438686a563a563858465867287a164517631653165a8))).map Grid.toRows)
private def box224_gram77_run32 : Option (Grid 12) := box224_gram77_run32Rows.map Grid.ofRows
private theorem box224_gram77_run32_eq : (box224_gram77_run0.bind (run (encodedSigns sides) 12 0x43a6438686a563a563858465867287a164517631653165a8)) = box224_gram77_run32 := by decide +kernel

private theorem box224_gram77_run : box224_gram73_right.bind (run (encodedSigns sides) 44 0x43a6438686a563a563858465867287a164517631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590a18663a5819573a47394a5747154a7939083a95391538053a143435175316531) = box224_gram77_run32 :=
  run_from_eq (encodedSigns sides) 32 12 0x43a6438686a563a563858465867287a164517631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590a18663a5819573a47394a5747154a7939083a95391538053a143435175316531 box224_gram77_run0_eq (box224_gram77_run32_eq)

def box224_gram77 : Tree 12 := .close 44 0x43a6438686a563a563858465867287a164517631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590a18663a5819573a47394a5747154a7939083a95391538053a143435175316531
private theorem box224_gram77_checked : box224_gram77.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram73_right = true :=
  Tree.checkToFrom_close_eq box224_gram77_run (by decide +kernel)

def box224_gram73 : Tree 12 := .split 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351 3 5 (-81819349126356) box224_gram74 box224_gram77
private theorem box224_gram73_checked : box224_gram73.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram71_right = true :=
  Tree.checkToFrom_split_eq box224_gram73_run box224_gram73_left_eq box224_gram73_right_eq box224_gram74_checked box224_gram77_checked

def box224_gram71 : Tree 12 := .split 17 0x7154638175908195918390838053819580959183a053504175314031739498534351 1 3 (49597417201592) box224_gram72 box224_gram73
theorem box224_gram71_checked : box224_gram71.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram55_right = true :=
  Tree.checkToFrom_split_eq box224_gram71_run box224_gram71_left_eq box224_gram71_right_eq box224_gram72_checked box224_gram73_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
