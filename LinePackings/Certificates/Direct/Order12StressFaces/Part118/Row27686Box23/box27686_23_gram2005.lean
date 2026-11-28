module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1977_right.bind (run row27686Orientation.signs 3 0x61a575a1a471))).map Grid.toRows)
private def box27686_23_gram2005_run0 : Option (Grid 12) := box27686_23_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2005_run0_eq : (box27686_23_gram1977_right.bind (run row27686Orientation.signs 3 0x61a575a1a471)) = box27686_23_gram2005_run0 := by decide +kernel

private theorem box27686_23_gram2005_run : box27686_23_gram1977_right.bind (run row27686Orientation.signs 3 0x61a575a1a471) = box27686_23_gram2005_run0 :=
  box27686_23_gram2005_run0_eq

private def box27686_23_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2005_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram2005_left : Option (Grid 12) := box27686_23_gram2005_leftRows.map Grid.ofRows
private theorem box27686_23_gram2005_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2005_run0 0 0 3 7 (101695526944653) false = box27686_23_gram2005_left := by decide +kernel

private def box27686_23_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2005_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram2005_right : Option (Grid 12) := box27686_23_gram2005_rightRows.map Grid.ofRows
private theorem box27686_23_gram2005_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2005_run0 0 0 3 7 (101695526944653) true = box27686_23_gram2005_right := by decide +kernel

private def box27686_23_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2005_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031))).map Grid.toRows)
private def box27686_23_gram2006_run0 : Option (Grid 12) := box27686_23_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2006_run0_eq : (box27686_23_gram2005_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031)) = box27686_23_gram2006_run0 := by decide +kernel

private theorem box27686_23_gram2006_run : box27686_23_gram2005_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031) = box27686_23_gram2006_run0 :=
  box27686_23_gram2006_run0_eq

private def box27686_23_gram2006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2006_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram2006_left : Option (Grid 12) := box27686_23_gram2006_leftRows.map Grid.ofRows
private theorem box27686_23_gram2006_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2006_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram2006_left := by decide +kernel

private def box27686_23_gram2006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2006_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram2006_right : Option (Grid 12) := box27686_23_gram2006_rightRows.map Grid.ofRows
private theorem box27686_23_gram2006_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2006_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram2006_right := by decide +kernel

private def box27686_23_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2006_left.bind (run row27686Orientation.signs 20 0x6021213032a7a351327053717051954154314231213032a78073504375a15471a371437175317031))).map Grid.toRows)
private def box27686_23_gram2007_run0 : Option (Grid 12) := box27686_23_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2007_run0_eq : (box27686_23_gram2006_left.bind (run row27686Orientation.signs 20 0x6021213032a7a351327053717051954154314231213032a78073504375a15471a371437175317031)) = box27686_23_gram2007_run0 := by decide +kernel

private theorem box27686_23_gram2007_run : box27686_23_gram2006_left.bind (run row27686Orientation.signs 20 0x6021213032a7a351327053717051954154314231213032a78073504375a15471a371437175317031) = box27686_23_gram2007_run0 :=
  box27686_23_gram2007_run0_eq

private def box27686_23_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2007_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram2007_left : Option (Grid 12) := box27686_23_gram2007_leftRows.map Grid.ofRows
private theorem box27686_23_gram2007_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2007_run0 0 0 1 10 (151290085734442) false = box27686_23_gram2007_left := by decide +kernel

private def box27686_23_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2007_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram2007_right : Option (Grid 12) := box27686_23_gram2007_rightRows.map Grid.ofRows
private theorem box27686_23_gram2007_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2007_run0 0 0 1 10 (151290085734442) true = box27686_23_gram2007_right := by decide +kernel

private def box27686_23_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2007_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a76175a3514351a05150317621327061a59753765395439143635254715371a4514351705154314031a6212130632043a732a7527375a154a1a471a371a271a351))).map Grid.toRows)
private def box27686_23_gram2008_run0 : Option (Grid 12) := box27686_23_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2008_run0_eq : (box27686_23_gram2007_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a76175a3514351a05150317621327061a59753765395439143635254715371a4514351705154314031a6212130632043a732a7527375a154a1a471a371a271a351)) = box27686_23_gram2008_run0 := by decide +kernel

private def box27686_23_gram2008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2008_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a7))).map Grid.toRows)
private def box27686_23_gram2008_run32 : Option (Grid 12) := box27686_23_gram2008_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2008_run32_eq : (box27686_23_gram2008_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a7)) = box27686_23_gram2008_run32 := by decide +kernel

private def box27686_23_gram2008_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2008_run32.bind (run row27686Orientation.signs 5 0xa283a273a382826186b9))).map Grid.toRows)
private def box27686_23_gram2008_run64 : Option (Grid 12) := box27686_23_gram2008_run64Rows.map Grid.ofRows
private theorem box27686_23_gram2008_run64_eq : (box27686_23_gram2008_run32.bind (run row27686Orientation.signs 5 0xa283a273a382826186b9)) = box27686_23_gram2008_run64 := by decide +kernel

private theorem box27686_23_gram2008_run : box27686_23_gram2007_left.bind (run row27686Orientation.signs 69 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a76175a3514351a05150317621327061a59753765395439143635254715371a4514351705154314031a6212130632043a732a7527375a154a1a471a371a271a351) = box27686_23_gram2008_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a76175a3514351a05150317621327061a59753765395439143635254715371a4514351705154314031a6212130632043a732a7527375a154a1a471a371a271a351 box27686_23_gram2008_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a7 box27686_23_gram2008_run32_eq (box27686_23_gram2008_run64_eq))

def box27686_23_gram2008 : Tree 12 := .close 69 0xa283a273a382826186b996b898b661a58193a67196718621762198a082a032a0a940974086b961a596758193975395439143a6719571a271a45154314031762198a0a940213043a732a76175a3514351a05150317621327061a59753765395439143635254715371a4514351705154314031a6212130632043a732a7527375a154a1a471a371a271a351
private theorem box27686_23_gram2008_checked : box27686_23_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2007_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2008_run (by decide +kernel)

private def box27686_23_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2007_right.bind (run row27686Orientation.signs 11 0x72412130321021744271213042a732a7a273a451a351))).map Grid.toRows)
private def box27686_23_gram2009_run0 : Option (Grid 12) := box27686_23_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2009_run0_eq : (box27686_23_gram2007_right.bind (run row27686Orientation.signs 11 0x72412130321021744271213042a732a7a273a451a351)) = box27686_23_gram2009_run0 := by decide +kernel

private theorem box27686_23_gram2009_run : box27686_23_gram2007_right.bind (run row27686Orientation.signs 11 0x72412130321021744271213042a732a7a273a451a351) = box27686_23_gram2009_run0 :=
  box27686_23_gram2009_run0_eq

def box27686_23_gram2009 : Tree 12 := .close 11 0x72412130321021744271213042a732a7a273a451a351
private theorem box27686_23_gram2009_checked : box27686_23_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2007_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2009_run (by decide +kernel)

def box27686_23_gram2007 : Tree 12 := .split 20 0x6021213032a7a351327053717051954154314231213032a78073504375a15471a371437175317031 1 10 (151290085734442) box27686_23_gram2008 box27686_23_gram2009
private theorem box27686_23_gram2007_checked : box27686_23_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2006_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2007_run box27686_23_gram2007_left_eq box27686_23_gram2007_right_eq box27686_23_gram2008_checked box27686_23_gram2009_checked

private def box27686_23_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2006_right.bind (run row27686Orientation.signs 12 0x21306320403160213270213032a750739143a37143717031))).map Grid.toRows)
private def box27686_23_gram2010_run0 : Option (Grid 12) := box27686_23_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2010_run0_eq : (box27686_23_gram2006_right.bind (run row27686Orientation.signs 12 0x21306320403160213270213032a750739143a37143717031)) = box27686_23_gram2010_run0 := by decide +kernel

private theorem box27686_23_gram2010_run : box27686_23_gram2006_right.bind (run row27686Orientation.signs 12 0x21306320403160213270213032a750739143a37143717031) = box27686_23_gram2010_run0 :=
  box27686_23_gram2010_run0_eq

private def box27686_23_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2010_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram2010_left : Option (Grid 12) := box27686_23_gram2010_leftRows.map Grid.ofRows
private theorem box27686_23_gram2010_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2010_run0 0 0 1 10 (151290085734442) false = box27686_23_gram2010_left := by decide +kernel

private def box27686_23_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2010_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram2010_right : Option (Grid 12) := box27686_23_gram2010_rightRows.map Grid.ofRows
private theorem box27686_23_gram2010_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2010_run0 0 0 1 10 (151290085734442) true = box27686_23_gram2010_right := by decide +kernel

private def box27686_23_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2010_left.bind (run row27686Orientation.signs 32 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a587a380a3a372a671a2717621a9402130321021a76175a271a051503176212130321021a761a57653a0725371a2717051a6212130321021a787a175a1a471a271))).map Grid.toRows)
private def box27686_23_gram2011_run0 : Option (Grid 12) := box27686_23_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2011_run0_eq : (box27686_23_gram2010_left.bind (run row27686Orientation.signs 32 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a587a380a3a372a671a2717621a9402130321021a76175a271a051503176212130321021a761a57653a0725371a2717051a6212130321021a787a175a1a471a271)) = box27686_23_gram2011_run0 := by decide +kernel

private def box27686_23_gram2011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2011_run0.bind (run row27686Orientation.signs 19 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a5))).map Grid.toRows)
private def box27686_23_gram2011_run32 : Option (Grid 12) := box27686_23_gram2011_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2011_run32_eq : (box27686_23_gram2011_run0.bind (run row27686Orientation.signs 19 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a5)) = box27686_23_gram2011_run32 := by decide +kernel

private theorem box27686_23_gram2011_run : box27686_23_gram2010_left.bind (run row27686Orientation.signs 51 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a587a380a3a372a671a2717621a9402130321021a76175a271a051503176212130321021a761a57653a0725371a2717051a6212130321021a787a175a1a471a271) = box27686_23_gram2011_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a587a380a3a372a671a2717621a9402130321021a76175a271a051503176212130321021a761a57653a0725371a2717051a6212130321021a787a175a1a471a271 box27686_23_gram2011_run0_eq (box27686_23_gram2011_run32_eq)

def box27686_23_gram2011 : Tree 12 := .close 51 0x63a996b898b686a38673a372a671a2719631a6217621a321632198402130321084a721a761a587a380a3a372a671a2717621a9402130321021a76175a271a051503176212130321021a761a57653a0725371a2717051a6212130321021a787a175a1a471a271
private theorem box27686_23_gram2011_checked : box27686_23_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2010_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2011_run (by decide +kernel)

private def box27686_23_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2010_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_23_gram2012_run0 : Option (Grid 12) := box27686_23_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2012_run0_eq : (box27686_23_gram2010_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_23_gram2012_run0 := by decide +kernel

private theorem box27686_23_gram2012_run : box27686_23_gram2010_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_23_gram2012_run0 :=
  box27686_23_gram2012_run0_eq

def box27686_23_gram2012 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_23_gram2012_checked : box27686_23_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2010_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2012_run (by decide +kernel)

def box27686_23_gram2010 : Tree 12 := .split 12 0x21306320403160213270213032a750739143a37143717031 1 10 (151290085734442) box27686_23_gram2011 box27686_23_gram2012
private theorem box27686_23_gram2010_checked : box27686_23_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2006_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2010_run box27686_23_gram2010_left_eq box27686_23_gram2010_right_eq box27686_23_gram2011_checked box27686_23_gram2012_checked

def box27686_23_gram2006 : Tree 12 := .split 5 0x327043a7a273a3717031 1 7 (-60200440474821) box27686_23_gram2007 box27686_23_gram2010
private theorem box27686_23_gram2006_checked : box27686_23_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2005_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2006_run box27686_23_gram2006_left_eq box27686_23_gram2006_right_eq box27686_23_gram2007_checked box27686_23_gram2010_checked

private def box27686_23_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2005_right.bind (run row27686Orientation.signs 12 0x321021303210213032102130321032a7a351a273a3715371))).map Grid.toRows)
private def box27686_23_gram2013_run0 : Option (Grid 12) := box27686_23_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2013_run0_eq : (box27686_23_gram2005_right.bind (run row27686Orientation.signs 12 0x321021303210213032102130321032a7a351a273a3715371)) = box27686_23_gram2013_run0 := by decide +kernel

private theorem box27686_23_gram2013_run : box27686_23_gram2005_right.bind (run row27686Orientation.signs 12 0x321021303210213032102130321032a7a351a273a3715371) = box27686_23_gram2013_run0 :=
  box27686_23_gram2013_run0_eq

private def box27686_23_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2013_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram2013_left : Option (Grid 12) := box27686_23_gram2013_leftRows.map Grid.ofRows
private theorem box27686_23_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2013_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram2013_left := by decide +kernel

private def box27686_23_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2013_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram2013_right : Option (Grid 12) := box27686_23_gram2013_rightRows.map Grid.ofRows
private theorem box27686_23_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2013_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram2013_right := by decide +kernel

private def box27686_23_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2013_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_23_gram2014_run0 : Option (Grid 12) := box27686_23_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2014_run0_eq : (box27686_23_gram2013_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_23_gram2014_run0 := by decide +kernel

private theorem box27686_23_gram2014_run : box27686_23_gram2013_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_23_gram2014_run0 :=
  box27686_23_gram2014_run0_eq

def box27686_23_gram2014 : Tree 12 := .close 2 0xa1757531
private theorem box27686_23_gram2014_checked : box27686_23_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2013_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2014_run (by decide +kernel)

private def box27686_23_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2013_right.bind (run row27686Orientation.signs 20 0x72412130321042a721a7a273a372a27142712130321021a7a271a45154314231213032a7a3714371))).map Grid.toRows)
private def box27686_23_gram2015_run0 : Option (Grid 12) := box27686_23_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2015_run0_eq : (box27686_23_gram2013_right.bind (run row27686Orientation.signs 20 0x72412130321042a721a7a273a372a27142712130321021a7a271a45154314231213032a7a3714371)) = box27686_23_gram2015_run0 := by decide +kernel

private theorem box27686_23_gram2015_run : box27686_23_gram2013_right.bind (run row27686Orientation.signs 20 0x72412130321042a721a7a273a372a27142712130321021a7a271a45154314231213032a7a3714371) = box27686_23_gram2015_run0 :=
  box27686_23_gram2015_run0_eq

def box27686_23_gram2015 : Tree 12 := .close 20 0x72412130321042a721a7a273a372a27142712130321021a7a271a45154314231213032a7a3714371
private theorem box27686_23_gram2015_checked : box27686_23_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2013_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2015_run (by decide +kernel)

def box27686_23_gram2013 : Tree 12 := .split 12 0x321021303210213032102130321032a7a351a273a3715371 1 7 (-60200440474821) box27686_23_gram2014 box27686_23_gram2015
private theorem box27686_23_gram2013_checked : box27686_23_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2005_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2013_run box27686_23_gram2013_left_eq box27686_23_gram2013_right_eq box27686_23_gram2014_checked box27686_23_gram2015_checked

def box27686_23_gram2005 : Tree 12 := .split 3 0x61a575a1a471 3 7 (101695526944653) box27686_23_gram2006 box27686_23_gram2013
theorem box27686_23_gram2005_checked : box27686_23_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1977_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2005_run box27686_23_gram2005_left_eq box27686_23_gram2005_right_eq box27686_23_gram2006_checked box27686_23_gram2013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
