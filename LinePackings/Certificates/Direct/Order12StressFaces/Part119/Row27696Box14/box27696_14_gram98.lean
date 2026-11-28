module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram16_right.bind (run row27696Orientation.signs 3 0x718685767365))).map Grid.toRows)
private def box27696_14_gram98_run0 : Option (Grid 12) := box27696_14_gram98_run0Rows.map Grid.ofRows
private theorem box27696_14_gram98_run0_eq : (box27696_14_gram16_right.bind (run row27696Orientation.signs 3 0x718685767365)) = box27696_14_gram98_run0 := by decide +kernel

private theorem box27696_14_gram98_run : box27696_14_gram16_right.bind (run row27696Orientation.signs 3 0x718685767365) = box27696_14_gram98_run0 :=
  box27696_14_gram98_run0_eq

private def box27696_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram98_run0 0 0 7 11 (-69111477603310) false).map Grid.toRows)
private def box27696_14_gram98_left : Option (Grid 12) := box27696_14_gram98_leftRows.map Grid.ofRows
private theorem box27696_14_gram98_left_eq : splitChild? row27696Orientation.signs box27696_14_gram98_run0 0 0 7 11 (-69111477603310) false = box27696_14_gram98_left := by decide +kernel

private def box27696_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram98_run0 0 0 7 11 (-69111477603310) true).map Grid.toRows)
private def box27696_14_gram98_right : Option (Grid 12) := box27696_14_gram98_rightRows.map Grid.ofRows
private theorem box27696_14_gram98_right_eq : splitChild? row27696Orientation.signs box27696_14_gram98_run0 0 0 7 11 (-69111477603310) true = box27696_14_gram98_right := by decide +kernel

private theorem box27696_14_gram99_run : box27696_14_gram98_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram98_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram98_left

private def box27696_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram98_left 0 0 6 7 (124008998580606) false).map Grid.toRows)
private def box27696_14_gram99_left : Option (Grid 12) := box27696_14_gram99_leftRows.map Grid.ofRows
private theorem box27696_14_gram99_left_eq : splitChild? row27696Orientation.signs box27696_14_gram98_left 0 0 6 7 (124008998580606) false = box27696_14_gram99_left := by decide +kernel

private def box27696_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram98_left 0 0 6 7 (124008998580606) true).map Grid.toRows)
private def box27696_14_gram99_right : Option (Grid 12) := box27696_14_gram99_rightRows.map Grid.ofRows
private theorem box27696_14_gram99_right_eq : splitChild? row27696Orientation.signs box27696_14_gram98_left 0 0 6 7 (124008998580606) true = box27696_14_gram99_right := by decide +kernel

private def box27696_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram99_left.bind (run row27696Orientation.signs 2 0x75bab576))).map Grid.toRows)
private def box27696_14_gram100_run0 : Option (Grid 12) := box27696_14_gram100_run0Rows.map Grid.ofRows
private theorem box27696_14_gram100_run0_eq : (box27696_14_gram99_left.bind (run row27696Orientation.signs 2 0x75bab576)) = box27696_14_gram100_run0 := by decide +kernel

private theorem box27696_14_gram100_run : box27696_14_gram99_left.bind (run row27696Orientation.signs 2 0x75bab576) = box27696_14_gram100_run0 :=
  box27696_14_gram100_run0_eq

private def box27696_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram100_run0 0 0 7 11 (-88729030428164) false).map Grid.toRows)
private def box27696_14_gram100_left : Option (Grid 12) := box27696_14_gram100_leftRows.map Grid.ofRows
private theorem box27696_14_gram100_left_eq : splitChild? row27696Orientation.signs box27696_14_gram100_run0 0 0 7 11 (-88729030428164) false = box27696_14_gram100_left := by decide +kernel

private def box27696_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram100_run0 0 0 7 11 (-88729030428164) true).map Grid.toRows)
private def box27696_14_gram100_right : Option (Grid 12) := box27696_14_gram100_rightRows.map Grid.ofRows
private theorem box27696_14_gram100_right_eq : splitChild? row27696Orientation.signs box27696_14_gram100_run0 0 0 7 11 (-88729030428164) true = box27696_14_gram100_right := by decide +kernel

private def box27696_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram100_left.bind (run row27696Orientation.signs 32 0x73b8b3752130321073b83276b375706260312130321073b83276b375b18461842130321073b884a72130a4b7b4963276a695a395a475b37575baa3b873b8a8b764b7b39795b6b576))).map Grid.toRows)
private def box27696_14_gram101_run0 : Option (Grid 12) := box27696_14_gram101_run0Rows.map Grid.ofRows
private theorem box27696_14_gram101_run0_eq : (box27696_14_gram100_left.bind (run row27696Orientation.signs 32 0x73b8b3752130321073b83276b375706260312130321073b83276b375b18461842130321073b884a72130a4b7b4963276a695a395a475b37575baa3b873b8a8b764b7b39795b6b576)) = box27696_14_gram101_run0 := by decide +kernel

private def box27696_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram101_run0.bind (run row27696Orientation.signs 4 0x73b8b37521303210))).map Grid.toRows)
private def box27696_14_gram101_run32 : Option (Grid 12) := box27696_14_gram101_run32Rows.map Grid.ofRows
private theorem box27696_14_gram101_run32_eq : (box27696_14_gram101_run0.bind (run row27696Orientation.signs 4 0x73b8b37521303210)) = box27696_14_gram101_run32 := by decide +kernel

private theorem box27696_14_gram101_run : box27696_14_gram100_left.bind (run row27696Orientation.signs 36 0x73b8b3752130321073b83276b375706260312130321073b83276b375b18461842130321073b884a72130a4b7b4963276a695a395a475b37575baa3b873b8a8b764b7b39795b6b576) = box27696_14_gram101_run32 :=
  run_from_eq row27696Orientation.signs 32 4 0x73b8b3752130321073b83276b375706260312130321073b83276b375b18461842130321073b884a72130a4b7b4963276a695a395a475b37575baa3b873b8a8b764b7b39795b6b576 box27696_14_gram101_run0_eq (box27696_14_gram101_run32_eq)

private def box27696_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram101_run32 0 0 6 7 (109583074662457) false).map Grid.toRows)
private def box27696_14_gram101_left : Option (Grid 12) := box27696_14_gram101_leftRows.map Grid.ofRows
private theorem box27696_14_gram101_left_eq : splitChild? row27696Orientation.signs box27696_14_gram101_run32 0 0 6 7 (109583074662457) false = box27696_14_gram101_left := by decide +kernel

private def box27696_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram101_run32 0 0 6 7 (109583074662457) true).map Grid.toRows)
private def box27696_14_gram101_right : Option (Grid 12) := box27696_14_gram101_rightRows.map Grid.ofRows
private theorem box27696_14_gram101_right_eq : splitChild? row27696Orientation.signs box27696_14_gram101_run32 0 0 6 7 (109583074662457) true = box27696_14_gram101_right := by decide +kernel

private def box27696_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram101_left.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162b2612130321082b73276b17691a5a1757162b26182617351213032103276b176716273512130321032a9a3869276716221303210a6b7509797b6327621303210))).map Grid.toRows)
private def box27696_14_gram102_run0 : Option (Grid 12) := box27696_14_gram102_run0Rows.map Grid.ofRows
private theorem box27696_14_gram102_run0_eq : (box27696_14_gram101_left.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162b2612130321082b73276b17691a5a1757162b26182617351213032103276b176716273512130321032a9a3869276716221303210a6b7509797b6327621303210)) = box27696_14_gram102_run0 := by decide +kernel

private def box27696_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram102_run0.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162))).map Grid.toRows)
private def box27696_14_gram102_run32 : Option (Grid 12) := box27696_14_gram102_run32Rows.map Grid.ofRows
private theorem box27696_14_gram102_run32_eq : (box27696_14_gram102_run0.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162)) = box27696_14_gram102_run32 := by decide +kernel

private def box27696_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram102_run32.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a386))).map Grid.toRows)
private def box27696_14_gram102_run64 : Option (Grid 12) := box27696_14_gram102_run64Rows.map Grid.ofRows
private theorem box27696_14_gram102_run64_eq : (box27696_14_gram102_run32.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a386)) = box27696_14_gram102_run64 := by decide +kernel

private def box27696_14_gram102_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram102_run64.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062))).map Grid.toRows)
private def box27696_14_gram102_run96 : Option (Grid 12) := box27696_14_gram102_run96Rows.map Grid.ofRows
private theorem box27696_14_gram102_run96_eq : (box27696_14_gram102_run64.bind (run row27696Orientation.signs 32 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062)) = box27696_14_gram102_run96 := by decide +kernel

private def box27696_14_gram102_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram102_run96.bind (run row27696Orientation.signs 3 0x907470924091))).map Grid.toRows)
private def box27696_14_gram102_run128 : Option (Grid 12) := box27696_14_gram102_run128Rows.map Grid.ofRows
private theorem box27696_14_gram102_run128_eq : (box27696_14_gram102_run96.bind (run row27696Orientation.signs 3 0x907470924091)) = box27696_14_gram102_run128 := by decide +kernel

private theorem box27696_14_gram102_run : box27696_14_gram101_left.bind (run row27696Orientation.signs 131 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162b2612130321082b73276b17691a5a1757162b26182617351213032103276b176716273512130321032a9a3869276716221303210a6b7509797b6327621303210) = box27696_14_gram102_run128 :=
  run_from_eq row27696Orientation.signs 32 99 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162b2612130321082b73276b17691a5a1757162b26182617351213032103276b176716273512130321032a9a3869276716221303210a6b7509797b6327621303210 box27696_14_gram102_run0_eq (run_from_eq row27696Orientation.signs 32 67 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162 box27696_14_gram102_run32_eq (run_from_eq row27696Orientation.signs 32 35 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a386 box27696_14_gram102_run64_eq (run_from_eq row27696Orientation.signs 32 3 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062 box27696_14_gram102_run96_eq (box27696_14_gram102_run128_eq))))

def box27696_14_gram102 : Tree 12 := .close 131 0x907470924091976192619741903191302130327690766083607271627062867180617351705180312130321063b932a9a3b8a287718682768176b37560835073607271627062867153718061735170518031b3212130321032a9a287a3867186b176817661846083507360727162867153718061705180312130321032a982b784a7a287a3867186817650736072716286715371b261735170512130321032a9a4b782b7a287b496a3867186b176716264818671b2612130321032a982b7a287b17681767162b2612130321082b73276b17691a5a1757162b26182617351213032103276b176716273512130321032a9a3869276716221303210a6b7509797b6327621303210
private theorem box27696_14_gram102_checked : box27696_14_gram102.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram102_run (by decide +kernel)

private def box27696_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram101_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_14_gram103_run0 : Option (Grid 12) := box27696_14_gram103_run0Rows.map Grid.ofRows
private theorem box27696_14_gram103_run0_eq : (box27696_14_gram101_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_14_gram103_run0 := by decide +kernel

private theorem box27696_14_gram103_run : box27696_14_gram101_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_14_gram103_run0 :=
  box27696_14_gram103_run0_eq

def box27696_14_gram103 : Tree 12 := .close 1 0xb576
private theorem box27696_14_gram103_checked : box27696_14_gram103.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram103_run (by decide +kernel)

def box27696_14_gram101 : Tree 12 := .split 36 0x73b8b3752130321073b83276b375706260312130321073b83276b375b18461842130321073b884a72130a4b7b4963276a695a395a475b37575baa3b873b8a8b764b7b39795b6b576 6 7 (109583074662457) box27696_14_gram102 box27696_14_gram103
private theorem box27696_14_gram101_checked : box27696_14_gram101.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram101_run box27696_14_gram101_left_eq box27696_14_gram101_right_eq box27696_14_gram102_checked box27696_14_gram103_checked

private def box27696_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram100_right.bind (run row27696Orientation.signs 8 0x21303210213032767385618585baa8b7))).map Grid.toRows)
private def box27696_14_gram104_run0 : Option (Grid 12) := box27696_14_gram104_run0Rows.map Grid.ofRows
private theorem box27696_14_gram104_run0_eq : (box27696_14_gram100_right.bind (run row27696Orientation.signs 8 0x21303210213032767385618585baa8b7)) = box27696_14_gram104_run0 := by decide +kernel

private theorem box27696_14_gram104_run : box27696_14_gram100_right.bind (run row27696Orientation.signs 8 0x21303210213032767385618585baa8b7) = box27696_14_gram104_run0 :=
  box27696_14_gram104_run0_eq

private def box27696_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram104_run0 0 0 6 7 (109583074662457) false).map Grid.toRows)
private def box27696_14_gram104_left : Option (Grid 12) := box27696_14_gram104_leftRows.map Grid.ofRows
private theorem box27696_14_gram104_left_eq : splitChild? row27696Orientation.signs box27696_14_gram104_run0 0 0 6 7 (109583074662457) false = box27696_14_gram104_left := by decide +kernel

private def box27696_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram104_run0 0 0 6 7 (109583074662457) true).map Grid.toRows)
private def box27696_14_gram104_right : Option (Grid 12) := box27696_14_gram104_rightRows.map Grid.ofRows
private theorem box27696_14_gram104_right_eq : splitChild? row27696Orientation.signs box27696_14_gram104_run0 0 0 6 7 (109583074662457) true = box27696_14_gram104_right := by decide +kernel

private def box27696_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram104_left.bind (run row27696Orientation.signs 9 0x827171622130321021303210213032763210))).map Grid.toRows)
private def box27696_14_gram105_run0 : Option (Grid 12) := box27696_14_gram105_run0Rows.map Grid.ofRows
private theorem box27696_14_gram105_run0_eq : (box27696_14_gram104_left.bind (run row27696Orientation.signs 9 0x827171622130321021303210213032763210)) = box27696_14_gram105_run0 := by decide +kernel

private theorem box27696_14_gram105_run : box27696_14_gram104_left.bind (run row27696Orientation.signs 9 0x827171622130321021303210213032763210) = box27696_14_gram105_run0 :=
  box27696_14_gram105_run0_eq

private def box27696_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram105_run0 0 0 7 11 (-78920254015737) false).map Grid.toRows)
private def box27696_14_gram105_left : Option (Grid 12) := box27696_14_gram105_leftRows.map Grid.ofRows
private theorem box27696_14_gram105_left_eq : splitChild? row27696Orientation.signs box27696_14_gram105_run0 0 0 7 11 (-78920254015737) false = box27696_14_gram105_left := by decide +kernel

private def box27696_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram105_run0 0 0 7 11 (-78920254015737) true).map Grid.toRows)
private def box27696_14_gram105_right : Option (Grid 12) := box27696_14_gram105_rightRows.map Grid.ofRows
private theorem box27696_14_gram105_right_eq : splitChild? row27696Orientation.signs box27696_14_gram105_run0 0 0 7 11 (-78920254015737) true = box27696_14_gram105_right := by decide +kernel

private def box27696_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram105_left.bind (run row27696Orientation.signs 8 0xa287738585ba75baa8b782b797b6b576))).map Grid.toRows)
private def box27696_14_gram106_run0 : Option (Grid 12) := box27696_14_gram106_run0Rows.map Grid.ofRows
private theorem box27696_14_gram106_run0_eq : (box27696_14_gram105_left.bind (run row27696Orientation.signs 8 0xa287738585ba75baa8b782b797b6b576)) = box27696_14_gram106_run0 := by decide +kernel

private theorem box27696_14_gram106_run : box27696_14_gram105_left.bind (run row27696Orientation.signs 8 0xa287738585ba75baa8b782b797b6b576) = box27696_14_gram106_run0 :=
  box27696_14_gram106_run0_eq

private def box27696_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram106_run0 0 0 6 7 (102370112703382) false).map Grid.toRows)
private def box27696_14_gram106_left : Option (Grid 12) := box27696_14_gram106_leftRows.map Grid.ofRows
private theorem box27696_14_gram106_left_eq : splitChild? row27696Orientation.signs box27696_14_gram106_run0 0 0 6 7 (102370112703382) false = box27696_14_gram106_left := by decide +kernel

private def box27696_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram106_run0 0 0 6 7 (102370112703382) true).map Grid.toRows)
private def box27696_14_gram106_right : Option (Grid 12) := box27696_14_gram106_rightRows.map Grid.ofRows
private theorem box27696_14_gram106_right_eq : splitChild? row27696Orientation.signs box27696_14_gram106_run0 0 0 6 7 (102370112703382) true = box27696_14_gram106_right := by decide +kernel

private def box27696_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram106_left.bind (run row27696Orientation.signs 27 0x312032a9a3862176a395a9b261722130321032a986b7a287a9b6a38671869276a395a9b286722130a3b8a6b782b797b6b27692763276))).map Grid.toRows)
private def box27696_14_gram107_run0 : Option (Grid 12) := box27696_14_gram107_run0Rows.map Grid.ofRows
private theorem box27696_14_gram107_run0_eq : (box27696_14_gram106_left.bind (run row27696Orientation.signs 27 0x312032a9a3862176a395a9b261722130321032a986b7a287a9b6a38671869276a395a9b286722130a3b8a6b782b797b6b27692763276)) = box27696_14_gram107_run0 := by decide +kernel

private theorem box27696_14_gram107_run : box27696_14_gram106_left.bind (run row27696Orientation.signs 27 0x312032a9a3862176a395a9b261722130321032a986b7a287a9b6a38671869276a395a9b286722130a3b8a6b782b797b6b27692763276) = box27696_14_gram107_run0 :=
  box27696_14_gram107_run0_eq

def box27696_14_gram107 : Tree 12 := .close 27 0x312032a9a3862176a395a9b261722130321032a986b7a287a9b6a38671869276a395a9b286722130a3b8a6b782b797b6b27692763276
private theorem box27696_14_gram107_checked : box27696_14_gram107.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram107_run (by decide +kernel)

private def box27696_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram106_right.bind (run row27696Orientation.signs 18 0x321032a9a9b6a38692762176a695a39561722130a6b797b695b6a3867186b57632768675))).map Grid.toRows)
private def box27696_14_gram108_run0 : Option (Grid 12) := box27696_14_gram108_run0Rows.map Grid.ofRows
private theorem box27696_14_gram108_run0_eq : (box27696_14_gram106_right.bind (run row27696Orientation.signs 18 0x321032a9a9b6a38692762176a695a39561722130a6b797b695b6a3867186b57632768675)) = box27696_14_gram108_run0 := by decide +kernel

private theorem box27696_14_gram108_run : box27696_14_gram106_right.bind (run row27696Orientation.signs 18 0x321032a9a9b6a38692762176a695a39561722130a6b797b695b6a3867186b57632768675) = box27696_14_gram108_run0 :=
  box27696_14_gram108_run0_eq

def box27696_14_gram108 : Tree 12 := .close 18 0x321032a9a9b6a38692762176a695a39561722130a6b797b695b6a3867186b57632768675
private theorem box27696_14_gram108_checked : box27696_14_gram108.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram108_run (by decide +kernel)

def box27696_14_gram106 : Tree 12 := .split 8 0xa287738585ba75baa8b782b797b6b576 6 7 (102370112703382) box27696_14_gram107 box27696_14_gram108
private theorem box27696_14_gram106_checked : box27696_14_gram106.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram106_run box27696_14_gram106_left_eq box27696_14_gram106_right_eq box27696_14_gram107_checked box27696_14_gram108_checked

private def box27696_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram105_right.bind (run row27696Orientation.signs 11 0x321021303210a2873276738585baa8b782b797b6b276))).map Grid.toRows)
private def box27696_14_gram109_run0 : Option (Grid 12) := box27696_14_gram109_run0Rows.map Grid.ofRows
private theorem box27696_14_gram109_run0_eq : (box27696_14_gram105_right.bind (run row27696Orientation.signs 11 0x321021303210a2873276738585baa8b782b797b6b276)) = box27696_14_gram109_run0 := by decide +kernel

private theorem box27696_14_gram109_run : box27696_14_gram105_right.bind (run row27696Orientation.signs 11 0x321021303210a2873276738585baa8b782b797b6b276) = box27696_14_gram109_run0 :=
  box27696_14_gram109_run0_eq

private def box27696_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram109_run0 0 0 6 7 (102370112703382) false).map Grid.toRows)
private def box27696_14_gram109_left : Option (Grid 12) := box27696_14_gram109_leftRows.map Grid.ofRows
private theorem box27696_14_gram109_left_eq : splitChild? row27696Orientation.signs box27696_14_gram109_run0 0 0 6 7 (102370112703382) false = box27696_14_gram109_left := by decide +kernel

private def box27696_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram109_run0 0 0 6 7 (102370112703382) true).map Grid.toRows)
private def box27696_14_gram109_right : Option (Grid 12) := box27696_14_gram109_rightRows.map Grid.ofRows
private theorem box27696_14_gram109_right_eq : splitChild? row27696Orientation.signs box27696_14_gram109_run0 0 0 6 7 (102370112703382) true = box27696_14_gram109_right := by decide +kernel

private def box27696_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram109_left.bind (run row27696Orientation.signs 30 0x71b8b1967196b17691748193617271622130321032a9a28761877186987692769174a9b271622130a3b886b782b7b39797b6b2769276327661858672))).map Grid.toRows)
private def box27696_14_gram110_run0 : Option (Grid 12) := box27696_14_gram110_run0Rows.map Grid.ofRows
private theorem box27696_14_gram110_run0_eq : (box27696_14_gram109_left.bind (run row27696Orientation.signs 30 0x71b8b1967196b17691748193617271622130321032a9a28761877186987692769174a9b271622130a3b886b782b7b39797b6b2769276327661858672)) = box27696_14_gram110_run0 := by decide +kernel

private theorem box27696_14_gram110_run : box27696_14_gram109_left.bind (run row27696Orientation.signs 30 0x71b8b1967196b17691748193617271622130321032a9a28761877186987692769174a9b271622130a3b886b782b7b39797b6b2769276327661858672) = box27696_14_gram110_run0 :=
  box27696_14_gram110_run0_eq

def box27696_14_gram110 : Tree 12 := .close 30 0x71b8b1967196b17691748193617271622130321032a9a28761877186987692769174a9b271622130a3b886b782b7b39797b6b2769276327661858672
private theorem box27696_14_gram110_checked : box27696_14_gram110.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram110_run (by decide +kernel)

private def box27696_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram109_right.bind (run row27696Orientation.signs 13 0x321032a92176a9b261722130a3b8b3977186b276927632768672))).map Grid.toRows)
private def box27696_14_gram111_run0 : Option (Grid 12) := box27696_14_gram111_run0Rows.map Grid.ofRows
private theorem box27696_14_gram111_run0_eq : (box27696_14_gram109_right.bind (run row27696Orientation.signs 13 0x321032a92176a9b261722130a3b8b3977186b276927632768672)) = box27696_14_gram111_run0 := by decide +kernel

private theorem box27696_14_gram111_run : box27696_14_gram109_right.bind (run row27696Orientation.signs 13 0x321032a92176a9b261722130a3b8b3977186b276927632768672) = box27696_14_gram111_run0 :=
  box27696_14_gram111_run0_eq

def box27696_14_gram111 : Tree 12 := .close 13 0x321032a92176a9b261722130a3b8b3977186b276927632768672
private theorem box27696_14_gram111_checked : box27696_14_gram111.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram111_run (by decide +kernel)

def box27696_14_gram109 : Tree 12 := .split 11 0x321021303210a2873276738585baa8b782b797b6b276 6 7 (102370112703382) box27696_14_gram110 box27696_14_gram111
private theorem box27696_14_gram109_checked : box27696_14_gram109.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram109_run box27696_14_gram109_left_eq box27696_14_gram109_right_eq box27696_14_gram110_checked box27696_14_gram111_checked

def box27696_14_gram105 : Tree 12 := .split 9 0x827171622130321021303210213032763210 7 11 (-78920254015737) box27696_14_gram106 box27696_14_gram109
private theorem box27696_14_gram105_checked : box27696_14_gram105.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram105_run box27696_14_gram105_left_eq box27696_14_gram105_right_eq box27696_14_gram106_checked box27696_14_gram109_checked

private def box27696_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram104_right.bind (run row27696Orientation.signs 9 0x312021766172716221307186327686753210))).map Grid.toRows)
private def box27696_14_gram112_run0 : Option (Grid 12) := box27696_14_gram112_run0Rows.map Grid.ofRows
private theorem box27696_14_gram112_run0_eq : (box27696_14_gram104_right.bind (run row27696Orientation.signs 9 0x312021766172716221307186327686753210)) = box27696_14_gram112_run0 := by decide +kernel

private theorem box27696_14_gram112_run : box27696_14_gram104_right.bind (run row27696Orientation.signs 9 0x312021766172716221307186327686753210) = box27696_14_gram112_run0 :=
  box27696_14_gram112_run0_eq

def box27696_14_gram112 : Tree 12 := .close 9 0x312021766172716221307186327686753210
private theorem box27696_14_gram112_checked : box27696_14_gram112.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram112_run (by decide +kernel)

def box27696_14_gram104 : Tree 12 := .split 8 0x21303210213032767385618585baa8b7 6 7 (109583074662457) box27696_14_gram105 box27696_14_gram112
private theorem box27696_14_gram104_checked : box27696_14_gram104.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram104_run box27696_14_gram104_left_eq box27696_14_gram104_right_eq box27696_14_gram105_checked box27696_14_gram112_checked

def box27696_14_gram100 : Tree 12 := .split 2 0x75bab576 7 11 (-88729030428164) box27696_14_gram101 box27696_14_gram104
private theorem box27696_14_gram100_checked : box27696_14_gram100.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram100_run box27696_14_gram100_left_eq box27696_14_gram100_right_eq box27696_14_gram101_checked box27696_14_gram104_checked

private def box27696_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram99_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_14_gram113_run0 : Option (Grid 12) := box27696_14_gram113_run0Rows.map Grid.ofRows
private theorem box27696_14_gram113_run0_eq : (box27696_14_gram99_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_14_gram113_run0 := by decide +kernel

private theorem box27696_14_gram113_run : box27696_14_gram99_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_14_gram113_run0 :=
  box27696_14_gram113_run0_eq

def box27696_14_gram113 : Tree 12 := .close 1 0xb576
private theorem box27696_14_gram113_checked : box27696_14_gram113.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram113_run (by decide +kernel)

def box27696_14_gram99 : Tree 12 := .split 0 0x0 6 7 (124008998580606) box27696_14_gram100 box27696_14_gram113
private theorem box27696_14_gram99_checked : box27696_14_gram99.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram99_run box27696_14_gram99_left_eq box27696_14_gram99_right_eq box27696_14_gram100_checked box27696_14_gram113_checked

private def box27696_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram98_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7))).map Grid.toRows)
private def box27696_14_gram114_run0 : Option (Grid 12) := box27696_14_gram114_run0Rows.map Grid.ofRows
private theorem box27696_14_gram114_run0_eq : (box27696_14_gram98_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7)) = box27696_14_gram114_run0 := by decide +kernel

private theorem box27696_14_gram114_run : box27696_14_gram98_right.bind (run row27696Orientation.signs 2 0xb7a8a8b7) = box27696_14_gram114_run0 :=
  box27696_14_gram114_run0_eq

def box27696_14_gram114 : Tree 12 := .close 2 0xb7a8a8b7
private theorem box27696_14_gram114_checked : box27696_14_gram114.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram114_run (by decide +kernel)

def box27696_14_gram98 : Tree 12 := .split 3 0x718685767365 7 11 (-69111477603310) box27696_14_gram99 box27696_14_gram114
theorem box27696_14_gram98_checked : box27696_14_gram98.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram98_run box27696_14_gram98_left_eq box27696_14_gram98_right_eq box27696_14_gram99_checked box27696_14_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
