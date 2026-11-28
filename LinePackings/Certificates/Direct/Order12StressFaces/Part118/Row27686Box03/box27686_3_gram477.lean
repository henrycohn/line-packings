module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram463_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_3_gram477_run0 : Option (Grid 12) := box27686_3_gram477_run0Rows.map Grid.ofRows
private theorem box27686_3_gram477_run0_eq : (box27686_3_gram463_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_3_gram477_run0 := by decide +kernel

private theorem box27686_3_gram477_run : box27686_3_gram463_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_3_gram477_run0 :=
  box27686_3_gram477_run0_eq

private def box27686_3_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram477_run0 0 0 1 7 (-38880622799190) false).map Grid.toRows)
private def box27686_3_gram477_left : Option (Grid 12) := box27686_3_gram477_leftRows.map Grid.ofRows
private theorem box27686_3_gram477_left_eq : splitChild? row27686Orientation.signs box27686_3_gram477_run0 0 0 1 7 (-38880622799190) false = box27686_3_gram477_left := by decide +kernel

private def box27686_3_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram477_run0 0 0 1 7 (-38880622799190) true).map Grid.toRows)
private def box27686_3_gram477_right : Option (Grid 12) := box27686_3_gram477_rightRows.map Grid.ofRows
private theorem box27686_3_gram477_right_eq : splitChild? row27686Orientation.signs box27686_3_gram477_run0 0 0 1 7 (-38880622799190) true = box27686_3_gram477_right := by decide +kernel

private def box27686_3_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram477_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031))).map Grid.toRows)
private def box27686_3_gram478_run0 : Option (Grid 12) := box27686_3_gram478_run0Rows.map Grid.ofRows
private theorem box27686_3_gram478_run0_eq : (box27686_3_gram477_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031)) = box27686_3_gram478_run0 := by decide +kernel

private theorem box27686_3_gram478_run : box27686_3_gram477_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031) = box27686_3_gram478_run0 :=
  box27686_3_gram478_run0_eq

def box27686_3_gram478 : Tree 12 := .close 8 0x817481738490984084a78073a4717031
private theorem box27686_3_gram478_checked : box27686_3_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram477_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram478_run (by decide +kernel)

private theorem box27686_3_gram479_run : box27686_3_gram477_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram477_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram477_right

private def box27686_3_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram477_right 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram479_left : Option (Grid 12) := box27686_3_gram479_leftRows.map Grid.ofRows
private theorem box27686_3_gram479_left_eq : splitChild? row27686Orientation.signs box27686_3_gram477_right 0 0 1 10 (38880622799189) false = box27686_3_gram479_left := by decide +kernel

private def box27686_3_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram477_right 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram479_right : Option (Grid 12) := box27686_3_gram479_rightRows.map Grid.ofRows
private theorem box27686_3_gram479_right_eq : splitChild? row27686Orientation.signs box27686_3_gram477_right 0 0 1 10 (38880622799189) true = box27686_3_gram479_right := by decide +kernel

private def box27686_3_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram479_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372327070818073765370818073637287a170818173807387a175a1a471))).map Grid.toRows)
private def box27686_3_gram480_run0 : Option (Grid 12) := box27686_3_gram480_run0Rows.map Grid.ofRows
private theorem box27686_3_gram480_run0_eq : (box27686_3_gram479_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372327070818073765370818073637287a170818173807387a175a1a471)) = box27686_3_gram480_run0 := by decide +kernel

private theorem box27686_3_gram480_run : box27686_3_gram479_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372327070818073765370818073637287a170818173807387a175a1a471) = box27686_3_gram480_run0 :=
  box27686_3_gram480_run0_eq

private def box27686_3_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram480_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram480_left : Option (Grid 12) := box27686_3_gram480_leftRows.map Grid.ofRows
private theorem box27686_3_gram480_left_eq : splitChild? row27686Orientation.signs box27686_3_gram480_run0 0 0 3 7 (95474591658269) false = box27686_3_gram480_left := by decide +kernel

private def box27686_3_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram480_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram480_right : Option (Grid 12) := box27686_3_gram480_rightRows.map Grid.ofRows
private theorem box27686_3_gram480_right_eq : splitChild? row27686Orientation.signs box27686_3_gram480_run0 0 0 3 7 (95474591658269) true = box27686_3_gram480_right := by decide +kernel

private def box27686_3_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram480_left.bind (run row27686Orientation.signs 4 0x8490983084a78173))).map Grid.toRows)
private def box27686_3_gram481_run0 : Option (Grid 12) := box27686_3_gram481_run0Rows.map Grid.ofRows
private theorem box27686_3_gram481_run0_eq : (box27686_3_gram480_left.bind (run row27686Orientation.signs 4 0x8490983084a78173)) = box27686_3_gram481_run0 := by decide +kernel

private theorem box27686_3_gram481_run : box27686_3_gram480_left.bind (run row27686Orientation.signs 4 0x8490983084a78173) = box27686_3_gram481_run0 :=
  box27686_3_gram481_run0_eq

private def box27686_3_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram481_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram481_left : Option (Grid 12) := box27686_3_gram481_leftRows.map Grid.ofRows
private theorem box27686_3_gram481_left_eq : splitChild? row27686Orientation.signs box27686_3_gram481_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram481_left := by decide +kernel

private def box27686_3_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram481_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram481_right : Option (Grid 12) := box27686_3_gram481_rightRows.map Grid.ofRows
private theorem box27686_3_gram481_right_eq : splitChild? row27686Orientation.signs box27686_3_gram481_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram481_right := by decide +kernel

private def box27686_3_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram481_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_3_gram482_run0 : Option (Grid 12) := box27686_3_gram482_run0Rows.map Grid.ofRows
private theorem box27686_3_gram482_run0_eq : (box27686_3_gram481_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_3_gram482_run0 := by decide +kernel

private theorem box27686_3_gram482_run : box27686_3_gram481_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_3_gram482_run0 :=
  box27686_3_gram482_run0_eq

def box27686_3_gram482 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_3_gram482_checked : box27686_3_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram482_run (by decide +kernel)

private def box27686_3_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram481_right.bind (run row27686Orientation.signs 30 0x82b68273b25387a13210b398b58652868573827398408640213064a5a653637260724081854184903270527321738073765384a1a4715471a3717031))).map Grid.toRows)
private def box27686_3_gram483_run0 : Option (Grid 12) := box27686_3_gram483_run0Rows.map Grid.ofRows
private theorem box27686_3_gram483_run0_eq : (box27686_3_gram481_right.bind (run row27686Orientation.signs 30 0x82b68273b25387a13210b398b58652868573827398408640213064a5a653637260724081854184903270527321738073765384a1a4715471a3717031)) = box27686_3_gram483_run0 := by decide +kernel

private theorem box27686_3_gram483_run : box27686_3_gram481_right.bind (run row27686Orientation.signs 30 0x82b68273b25387a13210b398b58652868573827398408640213064a5a653637260724081854184903270527321738073765384a1a4715471a3717031) = box27686_3_gram483_run0 :=
  box27686_3_gram483_run0_eq

def box27686_3_gram483 : Tree 12 := .close 30 0x82b68273b25387a13210b398b58652868573827398408640213064a5a653637260724081854184903270527321738073765384a1a4715471a3717031
private theorem box27686_3_gram483_checked : box27686_3_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram481_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram483_run (by decide +kernel)

def box27686_3_gram481 : Tree 12 := .split 4 0x8490983084a78173 1 7 (-27048756216819) box27686_3_gram482 box27686_3_gram483
private theorem box27686_3_gram481_checked : box27686_3_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram481_run box27686_3_gram481_left_eq box27686_3_gram481_right_eq box27686_3_gram482_checked box27686_3_gram483_checked

private def box27686_3_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram480_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a0817081408195419831903180318490439032708640438764a591838173807376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270))).map Grid.toRows)
private def box27686_3_gram484_run0 : Option (Grid 12) := box27686_3_gram484_run0Rows.map Grid.ofRows
private theorem box27686_3_gram484_run0_eq : (box27686_3_gram480_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a0817081408195419831903180318490439032708640438764a591838173807376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270)) = box27686_3_gram484_run0 := by decide +kernel

private def box27686_3_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram484_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a081708140819541983190318031))).map Grid.toRows)
private def box27686_3_gram484_run32 : Option (Grid 12) := box27686_3_gram484_run32Rows.map Grid.ofRows
private theorem box27686_3_gram484_run32_eq : (box27686_3_gram484_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a081708140819541983190318031)) = box27686_3_gram484_run32 := by decide +kernel

private def box27686_3_gram484_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram484_run32.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6983163709650864086b996b8608764a5a6535043637260727632))).map Grid.toRows)
private def box27686_3_gram484_run64 : Option (Grid 12) := box27686_3_gram484_run64Rows.map Grid.ofRows
private theorem box27686_3_gram484_run64_eq : (box27686_3_gram484_run32.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6983163709650864086b996b8608764a5a6535043637260727632)) = box27686_3_gram484_run64 := by decide +kernel

private theorem box27686_3_gram484_run : box27686_3_gram480_right.bind (run row27686Orientation.signs 81 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a0817081408195419831903180318490439032708640438764a591838173807376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270) = box27686_3_gram484_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a0817081408195419831903180318490439032708640438764a591838173807376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270 box27686_3_gram484_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a081708140819541983190318031 box27686_3_gram484_run32_eq (box27686_3_gram484_run64_eq))

def box27686_3_gram484 : Tree 12 := .close 81 0x63b996b8b39898b6983163709650864086b996b8608764a5a653504363726072763254a1a4817081408180318490439032709650864063b996b8b398438764a58173a65350436372607287a184a154a150a1a481a0817081408195419831903180318490439032708640438764a591838173807376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270
private theorem box27686_3_gram484_checked : box27686_3_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram480_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram484_run (by decide +kernel)

def box27686_3_gram480 : Tree 12 := .split 20 0x765363727653637276536372327070818073765370818073637287a170818173807387a175a1a471 3 7 (95474591658269) box27686_3_gram481 box27686_3_gram484
private theorem box27686_3_gram480_checked : box27686_3_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram479_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram480_run box27686_3_gram480_left_eq box27686_3_gram480_right_eq box27686_3_gram481_checked box27686_3_gram484_checked

private theorem box27686_3_gram485_run : box27686_3_gram479_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram479_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram479_right

private def box27686_3_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram479_right 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram485_left : Option (Grid 12) := box27686_3_gram485_leftRows.map Grid.ofRows
private theorem box27686_3_gram485_left_eq : splitChild? row27686Orientation.signs box27686_3_gram479_right 0 0 3 7 (95474591658269) false = box27686_3_gram485_left := by decide +kernel

private def box27686_3_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram479_right 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram485_right : Option (Grid 12) := box27686_3_gram485_rightRows.map Grid.ofRows
private theorem box27686_3_gram485_right_eq : splitChild? row27686Orientation.signs box27686_3_gram479_right 0 0 3 7 (95474591658269) true = box27686_3_gram485_right := by decide +kernel

private def box27686_3_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram485_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_3_gram486_run0 : Option (Grid 12) := box27686_3_gram486_run0Rows.map Grid.ofRows
private theorem box27686_3_gram486_run0_eq : (box27686_3_gram485_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_3_gram486_run0 := by decide +kernel

private theorem box27686_3_gram486_run : box27686_3_gram485_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_3_gram486_run0 :=
  box27686_3_gram486_run0_eq

private def box27686_3_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram486_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram486_left : Option (Grid 12) := box27686_3_gram486_leftRows.map Grid.ofRows
private theorem box27686_3_gram486_left_eq : splitChild? row27686Orientation.signs box27686_3_gram486_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram486_left := by decide +kernel

private def box27686_3_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram486_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram486_right : Option (Grid 12) := box27686_3_gram486_rightRows.map Grid.ofRows
private theorem box27686_3_gram486_right_eq : splitChild? row27686Orientation.signs box27686_3_gram486_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram486_right := by decide +kernel

private def box27686_3_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram486_left.bind (run row27686Orientation.signs 26 0x8741849098407194917481749783918381738073984387a184a14081437184909180984084a743a78173807387a1a471a3717031))).map Grid.toRows)
private def box27686_3_gram487_run0 : Option (Grid 12) := box27686_3_gram487_run0Rows.map Grid.ofRows
private theorem box27686_3_gram487_run0_eq : (box27686_3_gram486_left.bind (run row27686Orientation.signs 26 0x8741849098407194917481749783918381738073984387a184a14081437184909180984084a743a78173807387a1a471a3717031)) = box27686_3_gram487_run0 := by decide +kernel

private theorem box27686_3_gram487_run : box27686_3_gram486_left.bind (run row27686Orientation.signs 26 0x8741849098407194917481749783918381738073984387a184a14081437184909180984084a743a78173807387a1a471a3717031) = box27686_3_gram487_run0 :=
  box27686_3_gram487_run0_eq

def box27686_3_gram487 : Tree 12 := .close 26 0x8741849098407194917481749783918381738073984387a184a14081437184909180984084a743a78173807387a1a471a3717031
private theorem box27686_3_gram487_checked : box27686_3_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram486_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram487_run (by decide +kernel)

private def box27686_3_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram486_right.bind (run row27686Orientation.signs 23 0x321076536072213063203210765360722130632084737653607253718490327098302173807375a1407170316320))).map Grid.toRows)
private def box27686_3_gram488_run0 : Option (Grid 12) := box27686_3_gram488_run0Rows.map Grid.ofRows
private theorem box27686_3_gram488_run0_eq : (box27686_3_gram486_right.bind (run row27686Orientation.signs 23 0x321076536072213063203210765360722130632084737653607253718490327098302173807375a1407170316320)) = box27686_3_gram488_run0 := by decide +kernel

private theorem box27686_3_gram488_run : box27686_3_gram486_right.bind (run row27686Orientation.signs 23 0x321076536072213063203210765360722130632084737653607253718490327098302173807375a1407170316320) = box27686_3_gram488_run0 :=
  box27686_3_gram488_run0_eq

private def box27686_3_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram488_run0 0 0 1 10 (50712489381559) false).map Grid.toRows)
private def box27686_3_gram488_left : Option (Grid 12) := box27686_3_gram488_leftRows.map Grid.ofRows
private theorem box27686_3_gram488_left_eq : splitChild? row27686Orientation.signs box27686_3_gram488_run0 0 0 1 10 (50712489381559) false = box27686_3_gram488_left := by decide +kernel

private def box27686_3_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram488_run0 0 0 1 10 (50712489381559) true).map Grid.toRows)
private def box27686_3_gram488_right : Option (Grid 12) := box27686_3_gram488_rightRows.map Grid.ofRows
private theorem box27686_3_gram488_right_eq : splitChild? row27686Orientation.signs box27686_3_gram488_run0 0 0 1 10 (50712489381559) true = box27686_3_gram488_right := by decide +kernel

private def box27686_3_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram488_left.bind (run row27686Orientation.signs 32 0x506363726072706276327651638761876087617563526152763250a1a08163a8a685527380735073a653637287a185a15371864064a585738173a0738073a6537653607287a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_3_gram489_run0 : Option (Grid 12) := box27686_3_gram489_run0Rows.map Grid.ofRows
private theorem box27686_3_gram489_run0_eq : (box27686_3_gram488_left.bind (run row27686Orientation.signs 32 0x506363726072706276327651638761876087617563526152763250a1a08163a8a685527380735073a653637287a185a15371864064a585738173a0738073a6537653607287a175a184a154a1a471a3716320)) = box27686_3_gram489_run0 := by decide +kernel

private def box27686_3_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram489_run0.bind (run row27686Orientation.signs 9 0x506363726072706276327651638761876087))).map Grid.toRows)
private def box27686_3_gram489_run32 : Option (Grid 12) := box27686_3_gram489_run32Rows.map Grid.ofRows
private theorem box27686_3_gram489_run32_eq : (box27686_3_gram489_run0.bind (run row27686Orientation.signs 9 0x506363726072706276327651638761876087)) = box27686_3_gram489_run32 := by decide +kernel

private theorem box27686_3_gram489_run : box27686_3_gram488_left.bind (run row27686Orientation.signs 41 0x506363726072706276327651638761876087617563526152763250a1a08163a8a685527380735073a653637287a185a15371864064a585738173a0738073a6537653607287a175a184a154a1a471a3716320) = box27686_3_gram489_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x506363726072706276327651638761876087617563526152763250a1a08163a8a685527380735073a653637287a185a15371864064a585738173a0738073a6537653607287a175a184a154a1a471a3716320 box27686_3_gram489_run0_eq (box27686_3_gram489_run32_eq)

def box27686_3_gram489 : Tree 12 := .close 41 0x506363726072706276327651638761876087617563526152763250a1a08163a8a685527380735073a653637287a185a15371864064a585738173a0738073a6537653607287a175a184a154a1a471a3716320
private theorem box27686_3_gram489_checked : box27686_3_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram488_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram489_run (by decide +kernel)

private def box27686_3_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram488_right.bind (run row27686Orientation.signs 31 0x21868176867561758265867361735263763263a886a5a685a653635287a185a153718640632064a58573827352738173607287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram490_run0 : Option (Grid 12) := box27686_3_gram490_run0Rows.map Grid.ofRows
private theorem box27686_3_gram490_run0_eq : (box27686_3_gram488_right.bind (run row27686Orientation.signs 31 0x21868176867561758265867361735263763263a886a5a685a653635287a185a153718640632064a58573827352738173607287a175a184a154a1a471a371)) = box27686_3_gram490_run0 := by decide +kernel

private theorem box27686_3_gram490_run : box27686_3_gram488_right.bind (run row27686Orientation.signs 31 0x21868176867561758265867361735263763263a886a5a685a653635287a185a153718640632064a58573827352738173607287a175a184a154a1a471a371) = box27686_3_gram490_run0 :=
  box27686_3_gram490_run0_eq

def box27686_3_gram490 : Tree 12 := .close 31 0x21868176867561758265867361735263763263a886a5a685a653635287a185a153718640632064a58573827352738173607287a175a184a154a1a471a371
private theorem box27686_3_gram490_checked : box27686_3_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram488_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram490_run (by decide +kernel)

def box27686_3_gram488 : Tree 12 := .split 23 0x321076536072213063203210765360722130632084737653607253718490327098302173807375a1407170316320 1 10 (50712489381559) box27686_3_gram489 box27686_3_gram490
private theorem box27686_3_gram488_checked : box27686_3_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram488_run box27686_3_gram488_left_eq box27686_3_gram488_right_eq box27686_3_gram489_checked box27686_3_gram490_checked

def box27686_3_gram486 : Tree 12 := .split 2 0x32707031 1 7 (-27048756216819) box27686_3_gram487 box27686_3_gram488
private theorem box27686_3_gram486_checked : box27686_3_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram486_run box27686_3_gram486_left_eq box27686_3_gram486_right_eq box27686_3_gram487_checked box27686_3_gram488_checked

private def box27686_3_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram485_right.bind (run row27686Orientation.signs 12 0x84738173807387a140818490918098308473817380737031))).map Grid.toRows)
private def box27686_3_gram491_run0 : Option (Grid 12) := box27686_3_gram491_run0Rows.map Grid.ofRows
private theorem box27686_3_gram491_run0_eq : (box27686_3_gram485_right.bind (run row27686Orientation.signs 12 0x84738173807387a140818490918098308473817380737031)) = box27686_3_gram491_run0 := by decide +kernel

private theorem box27686_3_gram491_run : box27686_3_gram485_right.bind (run row27686Orientation.signs 12 0x84738173807387a140818490918098308473817380737031) = box27686_3_gram491_run0 :=
  box27686_3_gram491_run0_eq

private def box27686_3_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram491_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram491_left : Option (Grid 12) := box27686_3_gram491_leftRows.map Grid.ofRows
private theorem box27686_3_gram491_left_eq : splitChild? row27686Orientation.signs box27686_3_gram491_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram491_left := by decide +kernel

private def box27686_3_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram491_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram491_right : Option (Grid 12) := box27686_3_gram491_rightRows.map Grid.ofRows
private theorem box27686_3_gram491_right_eq : splitChild? row27686Orientation.signs box27686_3_gram491_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram491_right := by decide +kernel

private def box27686_3_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram491_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490))).map Grid.toRows)
private def box27686_3_gram492_run0 : Option (Grid 12) := box27686_3_gram492_run0Rows.map Grid.ofRows
private theorem box27686_3_gram492_run0_eq : (box27686_3_gram491_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490)) = box27686_3_gram492_run0 := by decide +kernel

private theorem box27686_3_gram492_run : box27686_3_gram491_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490) = box27686_3_gram492_run0 :=
  box27686_3_gram492_run0_eq

def box27686_3_gram492 : Tree 12 := .close 6 0x8731817487a184a1a4718490
private theorem box27686_3_gram492_checked : box27686_3_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram492_run (by decide +kernel)

private def box27686_3_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram491_right.bind (run row27686Orientation.signs 21 0x6072765363206072765364518490632040818571547153713270a0738073607275a184a1a47143717031))).map Grid.toRows)
private def box27686_3_gram493_run0 : Option (Grid 12) := box27686_3_gram493_run0Rows.map Grid.ofRows
private theorem box27686_3_gram493_run0_eq : (box27686_3_gram491_right.bind (run row27686Orientation.signs 21 0x6072765363206072765364518490632040818571547153713270a0738073607275a184a1a47143717031)) = box27686_3_gram493_run0 := by decide +kernel

private theorem box27686_3_gram493_run : box27686_3_gram491_right.bind (run row27686Orientation.signs 21 0x6072765363206072765364518490632040818571547153713270a0738073607275a184a1a47143717031) = box27686_3_gram493_run0 :=
  box27686_3_gram493_run0_eq

private def box27686_3_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram493_run0 0 0 1 10 (50712489381559) false).map Grid.toRows)
private def box27686_3_gram493_left : Option (Grid 12) := box27686_3_gram493_leftRows.map Grid.ofRows
private theorem box27686_3_gram493_left_eq : splitChild? row27686Orientation.signs box27686_3_gram493_run0 0 0 1 10 (50712489381559) false = box27686_3_gram493_left := by decide +kernel

private def box27686_3_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram493_run0 0 0 1 10 (50712489381559) true).map Grid.toRows)
private def box27686_3_gram493_right : Option (Grid 12) := box27686_3_gram493_rightRows.map Grid.ofRows
private theorem box27686_3_gram493_right_eq : splitChild? row27686Orientation.signs box27686_3_gram493_run0 0 0 1 10 (50712489381559) true = box27686_3_gram493_right := by decide +kernel

private def box27686_3_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram493_left.bind (run row27686Orientation.signs 32 0x86b996b898b6965363529541637032709840864063b996b8b398528664a582656084827352738073a6536372607287a185a184a1708140815371645184909840864064a561a5a6859183857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_3_gram494_run0 : Option (Grid 12) := box27686_3_gram494_run0Rows.map Grid.ofRows
private theorem box27686_3_gram494_run0_eq : (box27686_3_gram493_left.bind (run row27686Orientation.signs 32 0x86b996b898b6965363529541637032709840864063b996b8b398528664a582656084827352738073a6536372607287a185a184a1708140815371645184909840864064a561a5a6859183857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_3_gram494_run0 := by decide +kernel

private def box27686_3_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram494_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6965363529541637032709840864063b996b8b398528664a5826560848273))).map Grid.toRows)
private def box27686_3_gram494_run32 : Option (Grid 12) := box27686_3_gram494_run32Rows.map Grid.ofRows
private theorem box27686_3_gram494_run32_eq : (box27686_3_gram494_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6965363529541637032709840864063b996b8b398528664a5826560848273)) = box27686_3_gram494_run32 := by decide +kernel

private theorem box27686_3_gram494_run : box27686_3_gram493_left.bind (run row27686Orientation.signs 50 0x86b996b898b6965363529541637032709840864063b996b8b398528664a582656084827352738073a6536372607287a185a184a1708140815371645184909840864064a561a5a6859183857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_3_gram494_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b6965363529541637032709840864063b996b8b398528664a582656084827352738073a6536372607287a185a184a1708140815371645184909840864064a561a5a6859183857381738073a653765387a185a175a184a154a1a471a3716320 box27686_3_gram494_run0_eq (box27686_3_gram494_run32_eq)

def box27686_3_gram494 : Tree 12 := .close 50 0x86b996b898b6965363529541637032709840864063b996b8b398528664a582656084827352738073a6536372607287a185a184a1708140815371645184909840864064a561a5a6859183857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_3_gram494_checked : box27686_3_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram493_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram494_run (by decide +kernel)

private def box27686_3_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram493_right.bind (run row27686Orientation.signs 32 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451a6909840864096b8a9749783607284a1a0814081547164519840864064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320))).map Grid.toRows)
private def box27686_3_gram495_run0 : Option (Grid 12) := box27686_3_gram495_run0Rows.map Grid.ofRows
private theorem box27686_3_gram495_run0_eq : (box27686_3_gram493_right.bind (run row27686Orientation.signs 32 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451a6909840864096b8a9749783607284a1a0814081547164519840864064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320)) = box27686_3_gram495_run0 := by decide +kernel

private def box27686_3_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram495_run0.bind (run row27686Orientation.signs 21 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451))).map Grid.toRows)
private def box27686_3_gram495_run32 : Option (Grid 12) := box27686_3_gram495_run32Rows.map Grid.ofRows
private theorem box27686_3_gram495_run32_eq : (box27686_3_gram495_run0.bind (run row27686Orientation.signs 21 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451)) = box27686_3_gram495_run32 := by decide +kernel

private theorem box27686_3_gram495_run : box27686_3_gram493_right.bind (run row27686Orientation.signs 53 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451a6909840864096b8a9749783607284a1a0814081547164519840864064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320) = box27686_3_gram495_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451a6909840864096b8a9749783607284a1a0814081547164519840864064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320 box27686_3_gram495_run0_eq (box27686_3_gram495_run32_eq)

def box27686_3_gram495 : Tree 12 := .close 53 0x70636372607270627632608176516387618760876375617576326340762063b960a996b8b39864a56451a6909840864096b8a9749783607284a1a0814081547164519840864064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320
private theorem box27686_3_gram495_checked : box27686_3_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram493_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram495_run (by decide +kernel)

def box27686_3_gram493 : Tree 12 := .split 21 0x6072765363206072765364518490632040818571547153713270a0738073607275a184a1a47143717031 1 10 (50712489381559) box27686_3_gram494 box27686_3_gram495
private theorem box27686_3_gram493_checked : box27686_3_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram491_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram493_run box27686_3_gram493_left_eq box27686_3_gram493_right_eq box27686_3_gram494_checked box27686_3_gram495_checked

def box27686_3_gram491 : Tree 12 := .split 12 0x84738173807387a140818490918098308473817380737031 1 7 (-27048756216819) box27686_3_gram492 box27686_3_gram493
private theorem box27686_3_gram491_checked : box27686_3_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram485_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram491_run box27686_3_gram491_left_eq box27686_3_gram491_right_eq box27686_3_gram492_checked box27686_3_gram493_checked

def box27686_3_gram485 : Tree 12 := .split 0 0x0 3 7 (95474591658269) box27686_3_gram486 box27686_3_gram491
private theorem box27686_3_gram485_checked : box27686_3_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram479_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram485_run box27686_3_gram485_left_eq box27686_3_gram485_right_eq box27686_3_gram486_checked box27686_3_gram491_checked

def box27686_3_gram479 : Tree 12 := .split 0 0x0 1 10 (38880622799189) box27686_3_gram480 box27686_3_gram485
private theorem box27686_3_gram479_checked : box27686_3_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram477_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram479_run box27686_3_gram479_left_eq box27686_3_gram479_right_eq box27686_3_gram480_checked box27686_3_gram485_checked

def box27686_3_gram477 : Tree 12 := .split 2 0x84934371 1 7 (-38880622799190) box27686_3_gram478 box27686_3_gram479
theorem box27686_3_gram477_checked : box27686_3_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram477_run box27686_3_gram477_left_eq box27686_3_gram477_right_eq box27686_3_gram478_checked box27686_3_gram479_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
