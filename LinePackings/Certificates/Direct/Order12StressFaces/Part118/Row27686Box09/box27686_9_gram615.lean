module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram609_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram615_run0 : Option (Grid 12) := box27686_9_gram615_run0Rows.map Grid.ofRows
private theorem box27686_9_gram615_run0_eq : (box27686_9_gram609_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram615_run0 := by decide +kernel

private theorem box27686_9_gram615_run : box27686_9_gram609_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram615_run0 :=
  box27686_9_gram615_run0_eq

private def box27686_9_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram615_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram615_left : Option (Grid 12) := box27686_9_gram615_leftRows.map Grid.ofRows
private theorem box27686_9_gram615_left_eq : splitChild? row27686Orientation.signs box27686_9_gram615_run0 0 0 1 10 (88640651402743) false = box27686_9_gram615_left := by decide +kernel

private def box27686_9_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram615_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram615_right : Option (Grid 12) := box27686_9_gram615_rightRows.map Grid.ofRows
private theorem box27686_9_gram615_right_eq : splitChild? row27686Orientation.signs box27686_9_gram615_run0 0 0 1 10 (88640651402743) true = box27686_9_gram615_right := by decide +kernel

private def box27686_9_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram615_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram616_run0 : Option (Grid 12) := box27686_9_gram616_run0Rows.map Grid.ofRows
private theorem box27686_9_gram616_run0_eq : (box27686_9_gram615_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram616_run0 := by decide +kernel

private theorem box27686_9_gram616_run : box27686_9_gram615_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram616_run0 :=
  box27686_9_gram616_run0_eq

private def box27686_9_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram616_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram616_left : Option (Grid 12) := box27686_9_gram616_leftRows.map Grid.ofRows
private theorem box27686_9_gram616_left_eq : splitChild? row27686Orientation.signs box27686_9_gram616_run0 0 0 3 7 (73244783899034) false = box27686_9_gram616_left := by decide +kernel

private def box27686_9_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram616_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram616_right : Option (Grid 12) := box27686_9_gram616_rightRows.map Grid.ofRows
private theorem box27686_9_gram616_right_eq : splitChild? row27686Orientation.signs box27686_9_gram616_run0 0 0 3 7 (73244783899034) true = box27686_9_gram616_right := by decide +kernel

private def box27686_9_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram616_left.bind (run row27686Orientation.signs 22 0x765321306320321098302130321081738073607287a121303210817387a18173217387a12130321021737031))).map Grid.toRows)
private def box27686_9_gram617_run0 : Option (Grid 12) := box27686_9_gram617_run0Rows.map Grid.ofRows
private theorem box27686_9_gram617_run0_eq : (box27686_9_gram616_left.bind (run row27686Orientation.signs 22 0x765321306320321098302130321081738073607287a121303210817387a18173217387a12130321021737031)) = box27686_9_gram617_run0 := by decide +kernel

private theorem box27686_9_gram617_run : box27686_9_gram616_left.bind (run row27686Orientation.signs 22 0x765321306320321098302130321081738073607287a121303210817387a18173217387a12130321021737031) = box27686_9_gram617_run0 :=
  box27686_9_gram617_run0_eq

private def box27686_9_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram617_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram617_left : Option (Grid 12) := box27686_9_gram617_leftRows.map Grid.ofRows
private theorem box27686_9_gram617_left_eq : splitChild? row27686Orientation.signs box27686_9_gram617_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram617_left := by decide +kernel

private def box27686_9_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram617_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram617_right : Option (Grid 12) := box27686_9_gram617_rightRows.map Grid.ofRows
private theorem box27686_9_gram617_right_eq : splitChild? row27686Orientation.signs box27686_9_gram617_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram617_right := by decide +kernel

private def box27686_9_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram617_left.bind (run row27686Orientation.signs 32 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a59174819397838573827352732173a6539843635287a184a1537143718490918063209810321084a743a7917497835273817321738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_9_gram618_run0 : Option (Grid 12) := box27686_9_gram618_run0Rows.map Grid.ofRows
private theorem box27686_9_gram618_run0_eq : (box27686_9_gram617_left.bind (run row27686Orientation.signs 32 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a59174819397838573827352732173a6539843635287a184a1537143718490918063209810321084a743a7917497835273817321738073607287a175a1a471a37153717031)) = box27686_9_gram618_run0 := by decide +kernel

private def box27686_9_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram618_run0.bind (run row27686Orientation.signs 24 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a591748193))).map Grid.toRows)
private def box27686_9_gram618_run32 : Option (Grid 12) := box27686_9_gram618_run32Rows.map Grid.ofRows
private theorem box27686_9_gram618_run32_eq : (box27686_9_gram618_run0.bind (run row27686Orientation.signs 24 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a591748193)) = box27686_9_gram618_run32 := by decide +kernel

private theorem box27686_9_gram618_run : box27686_9_gram617_left.bind (run row27686Orientation.signs 56 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a59174819397838573827352732173a6539843635287a184a1537143718490918063209810321084a743a7917497835273817321738073607287a175a1a471a37153717031) = box27686_9_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a59174819397838573827352732173a6539843635287a184a1537143718490918063209810321084a743a7917497835273817321738073607287a175a1a471a37153717031 box27686_9_gram618_run0_eq (box27686_9_gram618_run32_eq)

def box27686_9_gram618 : Tree 12 := .close 56 0x8176617581939173763287a163b996b8b3989174819397839173635287a19871973186219180984086a561a59174819397838573827352732173a6539843635287a184a1537143718490918063209810321084a743a7917497835273817321738073607287a175a1a471a37153717031
private theorem box27686_9_gram618_checked : box27686_9_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram618_run (by decide +kernel)

private def box27686_9_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram617_right.bind (run row27686Orientation.signs 32 0x706276816081618761758073763287a1321063a886a5a68585738173a65386537653635287a18571537121306320321052738173217387a175a1a37153717031))).map Grid.toRows)
private def box27686_9_gram619_run0 : Option (Grid 12) := box27686_9_gram619_run0Rows.map Grid.ofRows
private theorem box27686_9_gram619_run0_eq : (box27686_9_gram617_right.bind (run row27686Orientation.signs 32 0x706276816081618761758073763287a1321063a886a5a68585738173a65386537653635287a18571537121306320321052738173217387a175a1a37153717031)) = box27686_9_gram619_run0 := by decide +kernel

private theorem box27686_9_gram619_run : box27686_9_gram617_right.bind (run row27686Orientation.signs 32 0x706276816081618761758073763287a1321063a886a5a68585738173a65386537653635287a18571537121306320321052738173217387a175a1a37153717031) = box27686_9_gram619_run0 :=
  box27686_9_gram619_run0_eq

def box27686_9_gram619 : Tree 12 := .close 32 0x706276816081618761758073763287a1321063a886a5a68585738173a65386537653635287a18571537121306320321052738173217387a175a1a37153717031
private theorem box27686_9_gram619_checked : box27686_9_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram619_run (by decide +kernel)

def box27686_9_gram617 : Tree 12 := .split 22 0x765321306320321098302130321081738073607287a121303210817387a18173217387a12130321021737031 1 7 (-30143445767528) box27686_9_gram618 box27686_9_gram619
private theorem box27686_9_gram617_checked : box27686_9_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram616_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram617_run box27686_9_gram617_left_eq box27686_9_gram617_right_eq box27686_9_gram618_checked box27686_9_gram619_checked

private theorem box27686_9_gram620_run : box27686_9_gram616_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram616_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram616_right

private def box27686_9_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram616_right 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram620_left : Option (Grid 12) := box27686_9_gram620_leftRows.map Grid.ofRows
private theorem box27686_9_gram620_left_eq : splitChild? row27686Orientation.signs box27686_9_gram616_right 0 0 1 7 (-30143445767528) false = box27686_9_gram620_left := by decide +kernel

private def box27686_9_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram616_right 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram620_right : Option (Grid 12) := box27686_9_gram620_rightRows.map Grid.ofRows
private theorem box27686_9_gram620_right_eq : splitChild? row27686Orientation.signs box27686_9_gram616_right 0 0 1 7 (-30143445767528) true = box27686_9_gram620_right := by decide +kernel

private def box27686_9_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram620_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b18491748193978391738173807387a1403198409174849381939783a27321739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031))).map Grid.toRows)
private def box27686_9_gram621_run0 : Option (Grid 12) := box27686_9_gram621_run0Rows.map Grid.ofRows
private theorem box27686_9_gram621_run0_eq : (box27686_9_gram620_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b18491748193978391738173807387a1403198409174849381939783a27321739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031)) = box27686_9_gram621_run0 := by decide +kernel

private def box27686_9_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram621_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b1849174))).map Grid.toRows)
private def box27686_9_gram621_run32 : Option (Grid 12) := box27686_9_gram621_run32Rows.map Grid.ofRows
private theorem box27686_9_gram621_run32_eq : (box27686_9_gram621_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b1849174)) = box27686_9_gram621_run32 := by decide +kernel

private def box27686_9_gram621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram621_run32.bind (run row27686Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box27686_9_gram621_run64 : Option (Grid 12) := box27686_9_gram621_run64Rows.map Grid.ofRows
private theorem box27686_9_gram621_run64_eq : (box27686_9_gram621_run32.bind (run row27686Orientation.signs 1 0x90b8)) = box27686_9_gram621_run64 := by decide +kernel

private theorem box27686_9_gram621_run : box27686_9_gram620_left.bind (run row27686Orientation.signs 65 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b18491748193978391738173807387a1403198409174849381939783a27321739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031) = box27686_9_gram621_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b18491748193978391738173807387a1403198409174849381939783a27321739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031 box27686_9_gram621_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b1849174 box27686_9_gram621_run32_eq (box27686_9_gram621_run64_eq))

def box27686_9_gram621 : Tree 12 := .close 65 0x90b88073b07287a1b2a1ba81b7819871873190318031b198b1977194b184917481939783b1839183817387a1b78198718471874197318490b398b794b194b18491748193978391738173807387a1403198409174849381939783a27321739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031
private theorem box27686_9_gram621_checked : box27686_9_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram621_run (by decide +kernel)

private def box27686_9_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram620_right.bind (run row27686Orientation.signs 8 0x321021303210537121303210217375a1))).map Grid.toRows)
private def box27686_9_gram622_run0 : Option (Grid 12) := box27686_9_gram622_run0Rows.map Grid.ofRows
private theorem box27686_9_gram622_run0_eq : (box27686_9_gram620_right.bind (run row27686Orientation.signs 8 0x321021303210537121303210217375a1)) = box27686_9_gram622_run0 := by decide +kernel

private theorem box27686_9_gram622_run : box27686_9_gram620_right.bind (run row27686Orientation.signs 8 0x321021303210537121303210217375a1) = box27686_9_gram622_run0 :=
  box27686_9_gram622_run0_eq

private def box27686_9_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram622_run0 0 0 1 10 (76941210275700) false).map Grid.toRows)
private def box27686_9_gram622_left : Option (Grid 12) := box27686_9_gram622_leftRows.map Grid.ofRows
private theorem box27686_9_gram622_left_eq : splitChild? row27686Orientation.signs box27686_9_gram622_run0 0 0 1 10 (76941210275700) false = box27686_9_gram622_left := by decide +kernel

private def box27686_9_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram622_run0 0 0 1 10 (76941210275700) true).map Grid.toRows)
private def box27686_9_gram622_right : Option (Grid 12) := box27686_9_gram622_rightRows.map Grid.ofRows
private theorem box27686_9_gram622_right_eq : splitChild? row27686Orientation.signs box27686_9_gram622_run0 0 0 1 10 (76941210275700) true = box27686_9_gram622_right := by decide +kernel

private def box27686_9_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram622_left.bind (run row27686Orientation.signs 21 0x81766175763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_9_gram623_run0 : Option (Grid 12) := box27686_9_gram623_run0Rows.map Grid.ofRows
private theorem box27686_9_gram623_run0_eq : (box27686_9_gram622_left.bind (run row27686Orientation.signs 21 0x81766175763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371)) = box27686_9_gram623_run0 := by decide +kernel

private theorem box27686_9_gram623_run : box27686_9_gram622_left.bind (run row27686Orientation.signs 21 0x81766175763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371) = box27686_9_gram623_run0 :=
  box27686_9_gram623_run0_eq

def box27686_9_gram623 : Tree 12 := .close 21 0x81766175763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371
private theorem box27686_9_gram623_checked : box27686_9_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram622_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram623_run (by decide +kernel)

private def box27686_9_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram622_right.bind (run row27686Orientation.signs 23 0x5286867582735263763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_9_gram624_run0 : Option (Grid 12) := box27686_9_gram624_run0Rows.map Grid.ofRows
private theorem box27686_9_gram624_run0_eq : (box27686_9_gram622_right.bind (run row27686Orientation.signs 23 0x5286867582735263763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371)) = box27686_9_gram624_run0 := by decide +kernel

private theorem box27686_9_gram624_run : box27686_9_gram622_right.bind (run row27686Orientation.signs 23 0x5286867582735263763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371) = box27686_9_gram624_run0 :=
  box27686_9_gram624_run0_eq

def box27686_9_gram624 : Tree 12 := .close 23 0x5286867582735263763263a886a5a6858573a65386537653635287a185715371632052738173607287a175a1a371
private theorem box27686_9_gram624_checked : box27686_9_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram622_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram624_run (by decide +kernel)

def box27686_9_gram622 : Tree 12 := .split 8 0x321021303210537121303210217375a1 1 10 (76941210275700) box27686_9_gram623 box27686_9_gram624
private theorem box27686_9_gram622_checked : box27686_9_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram622_run box27686_9_gram622_left_eq box27686_9_gram622_right_eq box27686_9_gram623_checked box27686_9_gram624_checked

def box27686_9_gram620 : Tree 12 := .split 0 0x0 1 7 (-30143445767528) box27686_9_gram621 box27686_9_gram622
private theorem box27686_9_gram620_checked : box27686_9_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram620_run box27686_9_gram620_left_eq box27686_9_gram620_right_eq box27686_9_gram621_checked box27686_9_gram622_checked

def box27686_9_gram616 : Tree 12 := .split 1 0x75a1 3 7 (73244783899034) box27686_9_gram617 box27686_9_gram620
private theorem box27686_9_gram616_checked : box27686_9_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram616_run box27686_9_gram616_left_eq box27686_9_gram616_right_eq box27686_9_gram617_checked box27686_9_gram620_checked

private def box27686_9_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram615_right.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_9_gram625_run0 : Option (Grid 12) := box27686_9_gram625_run0Rows.map Grid.ofRows
private theorem box27686_9_gram625_run0_eq : (box27686_9_gram615_right.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_9_gram625_run0 := by decide +kernel

private theorem box27686_9_gram625_run : box27686_9_gram615_right.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_9_gram625_run0 :=
  box27686_9_gram625_run0_eq

private def box27686_9_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram625_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram625_left : Option (Grid 12) := box27686_9_gram625_leftRows.map Grid.ofRows
private theorem box27686_9_gram625_left_eq : splitChild? row27686Orientation.signs box27686_9_gram625_run0 0 0 3 7 (73244783899034) false = box27686_9_gram625_left := by decide +kernel

private def box27686_9_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram625_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram625_right : Option (Grid 12) := box27686_9_gram625_rightRows.map Grid.ofRows
private theorem box27686_9_gram625_right_eq : splitChild? row27686Orientation.signs box27686_9_gram625_run0 0 0 3 7 (73244783899034) true = box27686_9_gram625_right := by decide +kernel

private def box27686_9_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram625_left.bind (run row27686Orientation.signs 9 0x321021303210213032102173213032102173))).map Grid.toRows)
private def box27686_9_gram626_run0 : Option (Grid 12) := box27686_9_gram626_run0Rows.map Grid.ofRows
private theorem box27686_9_gram626_run0_eq : (box27686_9_gram625_left.bind (run row27686Orientation.signs 9 0x321021303210213032102173213032102173)) = box27686_9_gram626_run0 := by decide +kernel

private theorem box27686_9_gram626_run : box27686_9_gram625_left.bind (run row27686Orientation.signs 9 0x321021303210213032102173213032102173) = box27686_9_gram626_run0 :=
  box27686_9_gram626_run0_eq

private def box27686_9_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram626_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram626_left : Option (Grid 12) := box27686_9_gram626_leftRows.map Grid.ofRows
private theorem box27686_9_gram626_left_eq : splitChild? row27686Orientation.signs box27686_9_gram626_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram626_left := by decide +kernel

private def box27686_9_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram626_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram626_right : Option (Grid 12) := box27686_9_gram626_rightRows.map Grid.ofRows
private theorem box27686_9_gram626_right_eq : splitChild? row27686Orientation.signs box27686_9_gram626_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram626_right := by decide +kernel

private def box27686_9_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram626_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a27382732173807384a1a621321061a54031a62161a584938473a27381732173a653635287a15371437198306320321043a75273817321738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_9_gram627_run0 : Option (Grid 12) := box27686_9_gram627_run0Rows.map Grid.ofRows
private theorem box27686_9_gram627_run0_eq : (box27686_9_gram626_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a27382732173807384a1a621321061a54031a62161a584938473a27381732173a653635287a15371437198306320321043a75273817321738073607287a175a1a471a37153717031)) = box27686_9_gram627_run0 := by decide +kernel

private def box27686_9_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram627_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a273827321738073))).map Grid.toRows)
private def box27686_9_gram627_run32 : Option (Grid 12) := box27686_9_gram627_run32Rows.map Grid.ofRows
private theorem box27686_9_gram627_run32_eq : (box27686_9_gram627_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a273827321738073)) = box27686_9_gram627_run32 := by decide +kernel

private theorem box27686_9_gram627_run : box27686_9_gram626_left.bind (run row27686Orientation.signs 57 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a27382732173807384a1a621321061a54031a62161a584938473a27381732173a653635287a15371437198306320321043a75273817321738073607287a175a1a471a37153717031) = box27686_9_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a27382732173807384a1a621321061a54031a62161a584938473a27381732173a653635287a15371437198306320321043a75273817321738073607287a175a1a471a37153717031 box27686_9_gram627_run0_eq (box27686_9_gram627_run32_eq)

def box27686_9_gram627 : Tree 12 := .close 57 0x63b996b8b39898b66375967186719731762196b861a59174978376a287a1a6218621984061a5a62161a5a27382732173807384a1a621321061a54031a62161a584938473a27381732173a653635287a15371437198306320321043a75273817321738073607287a175a1a471a37153717031
private theorem box27686_9_gram627_checked : box27686_9_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram627_run (by decide +kernel)

private def box27686_9_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram626_right.bind (run row27686Orientation.signs 29 0x2186618286718261862161758273817387a176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a3715371))).map Grid.toRows)
private def box27686_9_gram628_run0 : Option (Grid 12) := box27686_9_gram628_run0Rows.map Grid.ofRows
private theorem box27686_9_gram628_run0_eq : (box27686_9_gram626_right.bind (run row27686Orientation.signs 29 0x2186618286718261862161758273817387a176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a3715371)) = box27686_9_gram628_run0 := by decide +kernel

private theorem box27686_9_gram628_run : box27686_9_gram626_right.bind (run row27686Orientation.signs 29 0x2186618286718261862161758273817387a176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a3715371) = box27686_9_gram628_run0 :=
  box27686_9_gram628_run0_eq

def box27686_9_gram628 : Tree 12 := .close 29 0x2186618286718261862161758273817387a176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a3715371
private theorem box27686_9_gram628_checked : box27686_9_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram628_run (by decide +kernel)

def box27686_9_gram626 : Tree 12 := .split 9 0x321021303210213032102173213032102173 1 7 (-30143445767528) box27686_9_gram627 box27686_9_gram628
private theorem box27686_9_gram626_checked : box27686_9_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram626_run box27686_9_gram626_left_eq box27686_9_gram626_right_eq box27686_9_gram627_checked box27686_9_gram628_checked

private def box27686_9_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram625_right.bind (run row27686Orientation.signs 2 0x32102173))).map Grid.toRows)
private def box27686_9_gram629_run0 : Option (Grid 12) := box27686_9_gram629_run0Rows.map Grid.ofRows
private theorem box27686_9_gram629_run0_eq : (box27686_9_gram625_right.bind (run row27686Orientation.signs 2 0x32102173)) = box27686_9_gram629_run0 := by decide +kernel

private theorem box27686_9_gram629_run : box27686_9_gram625_right.bind (run row27686Orientation.signs 2 0x32102173) = box27686_9_gram629_run0 :=
  box27686_9_gram629_run0_eq

private def box27686_9_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram629_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram629_left : Option (Grid 12) := box27686_9_gram629_leftRows.map Grid.ofRows
private theorem box27686_9_gram629_left_eq : splitChild? row27686Orientation.signs box27686_9_gram629_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram629_left := by decide +kernel

private def box27686_9_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram629_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram629_right : Option (Grid 12) := box27686_9_gram629_rightRows.map Grid.ofRows
private theorem box27686_9_gram629_right_eq : splitChild? row27686Orientation.signs box27686_9_gram629_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram629_right := by decide +kernel

private def box27686_9_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram629_left.bind (run row27686Orientation.signs 32 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a191748193978387a19840632084938193403184a0984021739143607253714371403184a084903270984084a743a7a0738073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram630_run0 : Option (Grid 12) := box27686_9_gram630_run0Rows.map Grid.ofRows
private theorem box27686_9_gram630_run0_eq : (box27686_9_gram629_left.bind (run row27686Orientation.signs 32 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a191748193978387a19840632084938193403184a0984021739143607253714371403184a084903270984084a743a7a0738073a07287a175a1a471a37143717031)) = box27686_9_gram630_run0 := by decide +kernel

private def box27686_9_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram630_run0.bind (run row27686Orientation.signs 32 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a1))).map Grid.toRows)
private def box27686_9_gram630_run32 : Option (Grid 12) := box27686_9_gram630_run32Rows.map Grid.ofRows
private theorem box27686_9_gram630_run32_eq : (box27686_9_gram630_run0.bind (run row27686Orientation.signs 32 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a1)) = box27686_9_gram630_run32 := by decide +kernel

private def box27686_9_gram630_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram630_run32.bind (run row27686Orientation.signs 12 0x9174819397839173607287a19174819397839173765387a1))).map Grid.toRows)
private def box27686_9_gram630_run64 : Option (Grid 12) := box27686_9_gram630_run64Rows.map Grid.ofRows
private theorem box27686_9_gram630_run64_eq : (box27686_9_gram630_run32.bind (run row27686Orientation.signs 12 0x9174819397839173607287a19174819397839173765387a1)) = box27686_9_gram630_run64 := by decide +kernel

private theorem box27686_9_gram630_run : box27686_9_gram629_left.bind (run row27686Orientation.signs 76 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a191748193978387a19840632084938193403184a0984021739143607253714371403184a084903270984084a743a7a0738073a07287a175a1a471a37143717031) = box27686_9_gram630_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a191748193978387a19840632084938193403184a0984021739143607253714371403184a084903270984084a743a7a0738073a07287a175a1a471a37143717031 box27686_9_gram630_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a1 box27686_9_gram630_run32_eq (box27686_9_gram630_run64_eq))

private def box27686_9_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram630_run64 0 0 1 10 (100340092529786) false).map Grid.toRows)
private def box27686_9_gram630_left : Option (Grid 12) := box27686_9_gram630_leftRows.map Grid.ofRows
private theorem box27686_9_gram630_left_eq : splitChild? row27686Orientation.signs box27686_9_gram630_run64 0 0 1 10 (100340092529786) false = box27686_9_gram630_left := by decide +kernel

private def box27686_9_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram630_run64 0 0 1 10 (100340092529786) true).map Grid.toRows)
private def box27686_9_gram630_right : Option (Grid 12) := box27686_9_gram630_rightRows.map Grid.ofRows
private theorem box27686_9_gram630_right_eq : splitChild? row27686Orientation.signs box27686_9_gram630_run64 0 0 1 10 (100340092529786) true = box27686_9_gram630_right := by decide +kernel

private def box27686_9_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram630_left.bind (run row27686Orientation.signs 32 0x81767695967561757653763287a196719571762063b960a996b8b39886a561a5a685a97481939173a6538653635285715371534197319840917481939783857352739173807387a175a184a154a1a471a37190316320))).map Grid.toRows)
private def box27686_9_gram631_run0 : Option (Grid 12) := box27686_9_gram631_run0Rows.map Grid.ofRows
private theorem box27686_9_gram631_run0_eq : (box27686_9_gram630_left.bind (run row27686Orientation.signs 32 0x81767695967561757653763287a196719571762063b960a996b8b39886a561a5a685a97481939173a6538653635285715371534197319840917481939783857352739173807387a175a184a154a1a471a37190316320)) = box27686_9_gram631_run0 := by decide +kernel

private def box27686_9_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram631_run0.bind (run row27686Orientation.signs 11 0x81767695967561757653763287a196719571762063b9))).map Grid.toRows)
private def box27686_9_gram631_run32 : Option (Grid 12) := box27686_9_gram631_run32Rows.map Grid.ofRows
private theorem box27686_9_gram631_run32_eq : (box27686_9_gram631_run0.bind (run row27686Orientation.signs 11 0x81767695967561757653763287a196719571762063b9)) = box27686_9_gram631_run32 := by decide +kernel

private theorem box27686_9_gram631_run : box27686_9_gram630_left.bind (run row27686Orientation.signs 43 0x81767695967561757653763287a196719571762063b960a996b8b39886a561a5a685a97481939173a6538653635285715371534197319840917481939783857352739173807387a175a184a154a1a471a37190316320) = box27686_9_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81767695967561757653763287a196719571762063b960a996b8b39886a561a5a685a97481939173a6538653635285715371534197319840917481939783857352739173807387a175a184a154a1a471a37190316320 box27686_9_gram631_run0_eq (box27686_9_gram631_run32_eq)

def box27686_9_gram631 : Tree 12 := .close 43 0x81767695967561757653763287a196719571762063b960a996b8b39886a561a5a685a97481939173a6538653635285715371534197319840917481939783857352739173807387a175a184a154a1a471a37190316320
private theorem box27686_9_gram631_checked : box27686_9_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram631_run (by decide +kernel)

private def box27686_9_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram630_right.bind (run row27686Orientation.signs 32 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174819397838273527391738073a653635287a1847154715371903140318490984043a791748193a9839783a27352739173807387a175a1a4718471a37190316320))).map Grid.toRows)
private def box27686_9_gram632_run0 : Option (Grid 12) := box27686_9_gram632_run0Rows.map Grid.ofRows
private theorem box27686_9_gram632_run0_eq : (box27686_9_gram630_right.bind (run row27686Orientation.signs 32 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174819397838273527391738073a653635287a1847154715371903140318490984043a791748193a9839783a27352739173807387a175a1a4718471a37190316320)) = box27686_9_gram632_run0 := by decide +kernel

private def box27686_9_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram632_run0.bind (run row27686Orientation.signs 32 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174))).map Grid.toRows)
private def box27686_9_gram632_run32 : Option (Grid 12) := box27686_9_gram632_run32Rows.map Grid.ofRows
private theorem box27686_9_gram632_run32_eq : (box27686_9_gram632_run0.bind (run row27686Orientation.signs 32 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174)) = box27686_9_gram632_run32 := by decide +kernel

private def box27686_9_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram632_run32.bind (run row27686Orientation.signs 4 0x9765967497837653))).map Grid.toRows)
private def box27686_9_gram632_run64 : Option (Grid 12) := box27686_9_gram632_run64Rows.map Grid.ofRows
private theorem box27686_9_gram632_run64_eq : (box27686_9_gram632_run32.bind (run row27686Orientation.signs 4 0x9765967497837653)) = box27686_9_gram632_run64 := by decide +kernel

private theorem box27686_9_gram632_run : box27686_9_gram630_right.bind (run row27686Orientation.signs 68 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174819397838273527391738073a653635287a1847154715371903140318490984043a791748193a9839783a27352739173807387a175a1a4718471a37190316320) = box27686_9_gram632_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174819397838273527391738073a653635287a1847154715371903140318490984043a791748193a9839783a27352739173807387a175a1a4718471a37190316320 box27686_9_gram632_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174 box27686_9_gram632_run32_eq (box27686_9_gram632_run64_eq))

def box27686_9_gram632 : Tree 12 := .close 68 0x97659674978376536453763287a195716471954197317621762063b961a960a996b8b39864a561a5a685a9749174819397839173635287a1857153419731a6218621984061a59174819397838273527391738073a653635287a1847154715371903140318490984043a791748193a9839783a27352739173807387a175a1a4718471a37190316320
private theorem box27686_9_gram632_checked : box27686_9_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram632_run (by decide +kernel)

def box27686_9_gram630 : Tree 12 := .split 76 0x9174819397839173607287a19174819397839173765387a1917481939783917387a184a1917481939783917387a19840917481939783917387a19174819397839173807387a1917481939783917387a191748193978387a191748193978387a19840632084938193403184a0984021739143607253714371403184a084903270984084a743a7a0738073a07287a175a1a471a37143717031 1 10 (100340092529786) box27686_9_gram631 box27686_9_gram632
private theorem box27686_9_gram630_checked : box27686_9_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram630_run box27686_9_gram630_left_eq box27686_9_gram630_right_eq box27686_9_gram631_checked box27686_9_gram632_checked

private def box27686_9_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram629_right.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210a27352738173607287a12130321081739753765387a1954121306320321081739143537140312130321043a72173607287a175a1a4715471a371437176517031))).map Grid.toRows)
private def box27686_9_gram633_run0 : Option (Grid 12) := box27686_9_gram633_run0Rows.map Grid.ofRows
private theorem box27686_9_gram633_run0_eq : (box27686_9_gram629_right.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210a27352738173607287a12130321081739753765387a1954121306320321081739143537140312130321043a72173607287a175a1a4715471a371437176517031)) = box27686_9_gram633_run0 := by decide +kernel

private def box27686_9_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram633_run0.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210))).map Grid.toRows)
private def box27686_9_gram633_run32 : Option (Grid 12) := box27686_9_gram633_run32Rows.map Grid.ofRows
private theorem box27686_9_gram633_run32_eq : (box27686_9_gram633_run0.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210)) = box27686_9_gram633_run32 := by decide +kernel

private def box27686_9_gram633_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram633_run32.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175))).map Grid.toRows)
private def box27686_9_gram633_run64 : Option (Grid 12) := box27686_9_gram633_run64Rows.map Grid.ofRows
private theorem box27686_9_gram633_run64_eq : (box27686_9_gram633_run32.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175)) = box27686_9_gram633_run64 := by decide +kernel

private def box27686_9_gram633_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram633_run64.bind (run row27686Orientation.signs 4 0x96809860964086b9))).map Grid.toRows)
private def box27686_9_gram633_run96 : Option (Grid 12) := box27686_9_gram633_run96Rows.map Grid.ofRows
private theorem box27686_9_gram633_run96_eq : (box27686_9_gram633_run64.bind (run row27686Orientation.signs 4 0x96809860964086b9)) = box27686_9_gram633_run96 := by decide +kernel

private theorem box27686_9_gram633_run : box27686_9_gram629_right.bind (run row27686Orientation.signs 100 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210a27352738173607287a12130321081739753765387a1954121306320321081739143537140312130321043a72173607287a175a1a4715471a371437176517031) = box27686_9_gram633_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210a27352738173607287a12130321081739753765387a1954121306320321081739143537140312130321043a72173607287a175a1a4715471a371437176517031 box27686_9_gram633_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210 box27686_9_gram633_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175 box27686_9_gram633_run64_eq (box27686_9_gram633_run96_eq)))

def box27686_9_gram633 : Tree 12 := .close 100 0x96809860964086b996b898b664a58073a65360728732763276816081a67196718671647163718261984096b863a884a798b66175978387a1a671967186717621984096b884a76175978382738173807387a18671762198402130321084a761a581738073765387a1a62161a5a6212130321061a5a2738173a62161a5a653635287a1213063203210a27352738173607287a12130321081739753765387a1954121306320321081739143537140312130321043a72173607287a175a1a4715471a371437176517031
private theorem box27686_9_gram633_checked : box27686_9_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram633_run (by decide +kernel)

def box27686_9_gram629 : Tree 12 := .split 2 0x32102173 1 7 (-30143445767528) box27686_9_gram630 box27686_9_gram633
private theorem box27686_9_gram629_checked : box27686_9_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram629_run box27686_9_gram629_left_eq box27686_9_gram629_right_eq box27686_9_gram630_checked box27686_9_gram633_checked

def box27686_9_gram625 : Tree 12 := .split 2 0x75a154a1 3 7 (73244783899034) box27686_9_gram626 box27686_9_gram629
private theorem box27686_9_gram625_checked : box27686_9_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram625_run box27686_9_gram625_left_eq box27686_9_gram625_right_eq box27686_9_gram626_checked box27686_9_gram629_checked

def box27686_9_gram615 : Tree 12 := .split 2 0x32707031 1 10 (88640651402743) box27686_9_gram616 box27686_9_gram625
theorem box27686_9_gram615_checked : box27686_9_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram615_run box27686_9_gram615_left_eq box27686_9_gram615_right_eq box27686_9_gram616_checked box27686_9_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
