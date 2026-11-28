module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.Bounds

/-! # Gram checks for row 23791 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_12_gram37_run : box23791_12_gram36_left.bind (run row23791Orientation.signs 0 0x0) = box23791_12_gram36_left :=
  run_from_zero row23791Orientation.signs 0 box23791_12_gram36_left

private def box23791_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram36_left 0 0 1 2 (86989327729276) false).map Grid.toRows)
private def box23791_12_gram37_left : Option (Grid 12) := box23791_12_gram37_leftRows.map Grid.ofRows
private theorem box23791_12_gram37_left_eq : splitChild? row23791Orientation.signs box23791_12_gram36_left 0 0 1 2 (86989327729276) false = box23791_12_gram37_left := by decide +kernel

private def box23791_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram36_left 0 0 1 2 (86989327729276) true).map Grid.toRows)
private def box23791_12_gram37_right : Option (Grid 12) := box23791_12_gram37_rightRows.map Grid.ofRows
private theorem box23791_12_gram37_right_eq : splitChild? row23791Orientation.signs box23791_12_gram36_left 0 0 1 2 (86989327729276) true = box23791_12_gram37_right := by decide +kernel

private def box23791_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram37_left.bind (run row23791Orientation.signs 8 0x3210b184842121606052502161204210))).map Grid.toRows)
private def box23791_12_gram38_run0 : Option (Grid 12) := box23791_12_gram38_run0Rows.map Grid.ofRows
private theorem box23791_12_gram38_run0_eq : (box23791_12_gram37_left.bind (run row23791Orientation.signs 8 0x3210b184842121606052502161204210)) = box23791_12_gram38_run0 := by decide +kernel

private theorem box23791_12_gram38_run : box23791_12_gram37_left.bind (run row23791Orientation.signs 8 0x3210b184842121606052502161204210) = box23791_12_gram38_run0 :=
  box23791_12_gram38_run0_eq

private def box23791_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram38_run0 0 0 0 7 (145985013243981) false).map Grid.toRows)
private def box23791_12_gram38_left : Option (Grid 12) := box23791_12_gram38_leftRows.map Grid.ofRows
private theorem box23791_12_gram38_left_eq : splitChild? row23791Orientation.signs box23791_12_gram38_run0 0 0 0 7 (145985013243981) false = box23791_12_gram38_left := by decide +kernel

private def box23791_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram38_run0 0 0 0 7 (145985013243981) true).map Grid.toRows)
private def box23791_12_gram38_right : Option (Grid 12) := box23791_12_gram38_rightRows.map Grid.ofRows
private theorem box23791_12_gram38_right_eq : splitChild? row23791Orientation.signs box23791_12_gram38_run0 0 0 0 7 (145985013243981) true = box23791_12_gram38_right := by decide +kernel

private def box23791_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram38_left.bind (run row23791Orientation.signs 4 0x813282618132b287))).map Grid.toRows)
private def box23791_12_gram39_run0 : Option (Grid 12) := box23791_12_gram39_run0Rows.map Grid.ofRows
private theorem box23791_12_gram39_run0_eq : (box23791_12_gram38_left.bind (run row23791Orientation.signs 4 0x813282618132b287)) = box23791_12_gram39_run0 := by decide +kernel

private theorem box23791_12_gram39_run : box23791_12_gram38_left.bind (run row23791Orientation.signs 4 0x813282618132b287) = box23791_12_gram39_run0 :=
  box23791_12_gram39_run0_eq

private def box23791_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram39_run0 0 0 1 2 (74040922521740) false).map Grid.toRows)
private def box23791_12_gram39_left : Option (Grid 12) := box23791_12_gram39_leftRows.map Grid.ofRows
private theorem box23791_12_gram39_left_eq : splitChild? row23791Orientation.signs box23791_12_gram39_run0 0 0 1 2 (74040922521740) false = box23791_12_gram39_left := by decide +kernel

private def box23791_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram39_run0 0 0 1 2 (74040922521740) true).map Grid.toRows)
private def box23791_12_gram39_right : Option (Grid 12) := box23791_12_gram39_rightRows.map Grid.ofRows
private theorem box23791_12_gram39_right_eq : splitChild? row23791Orientation.signs box23791_12_gram39_run0 0 0 1 2 (74040922521740) true = box23791_12_gram39_right := by decide +kernel

private def box23791_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram39_left.bind (run row23791Orientation.signs 27 0x721071b4b18484b2b18282617460b273b382813264814281b27182616421732171602160762073206052813282613251502161204210))).map Grid.toRows)
private def box23791_12_gram40_run0 : Option (Grid 12) := box23791_12_gram40_run0Rows.map Grid.ofRows
private theorem box23791_12_gram40_run0_eq : (box23791_12_gram39_left.bind (run row23791Orientation.signs 27 0x721071b4b18484b2b18282617460b273b382813264814281b27182616421732171602160762073206052813282613251502161204210)) = box23791_12_gram40_run0 := by decide +kernel

private theorem box23791_12_gram40_run : box23791_12_gram39_left.bind (run row23791Orientation.signs 27 0x721071b4b18484b2b18282617460b273b382813264814281b27182616421732171602160762073206052813282613251502161204210) = box23791_12_gram40_run0 :=
  box23791_12_gram40_run0_eq

def box23791_12_gram40 : Tree 12 := .close 27 0x721071b4b18484b2b18282617460b273b382813264814281b27182616421732171602160762073206052813282613251502161204210
private theorem box23791_12_gram40_checked : box23791_12_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram40_run (by decide +kernel)

private def box23791_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram39_right.bind (run row23791Orientation.signs 32 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231b273b38281328261b273b3829162813282619231b287918692839863873281328261632176206352615260527532813282618721732153215021732071203210))).map Grid.toRows)
private def box23791_12_gram41_run0 : Option (Grid 12) := box23791_12_gram41_run0Rows.map Grid.ofRows
private theorem box23791_12_gram41_run0_eq : (box23791_12_gram39_right.bind (run row23791Orientation.signs 32 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231b273b38281328261b273b3829162813282619231b287918692839863873281328261632176206352615260527532813282618721732153215021732071203210)) = box23791_12_gram41_run0 := by decide +kernel

private def box23791_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram41_run0.bind (run row23791Orientation.signs 32 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231))).map Grid.toRows)
private def box23791_12_gram41_run32 : Option (Grid 12) := box23791_12_gram41_run32Rows.map Grid.ofRows
private theorem box23791_12_gram41_run32_eq : (box23791_12_gram41_run0.bind (run row23791Orientation.signs 32 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231)) = box23791_12_gram41_run32 := by decide +kernel

private def box23791_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram41_run32.bind (run row23791Orientation.signs 15 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273))).map Grid.toRows)
private def box23791_12_gram41_run64 : Option (Grid 12) := box23791_12_gram41_run64Rows.map Grid.ofRows
private theorem box23791_12_gram41_run64_eq : (box23791_12_gram41_run32.bind (run row23791Orientation.signs 15 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273)) = box23791_12_gram41_run64 := by decide +kernel

private theorem box23791_12_gram41_run : box23791_12_gram39_right.bind (run row23791Orientation.signs 79 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231b273b38281328261b273b3829162813282619231b287918692839863873281328261632176206352615260527532813282618721732153215021732071203210) = box23791_12_gram41_run64 :=
  run_from_eq row23791Orientation.signs 32 47 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231b273b38281328261b273b3829162813282619231b287918692839863873281328261632176206352615260527532813282618721732153215021732071203210 box23791_12_gram41_run0_eq (run_from_eq row23791Orientation.signs 32 15 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231 box23791_12_gram41_run32_eq (box23791_12_gram41_run64_eq))

private def box23791_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram41_run64 0 0 0 7 (135550757129871) false).map Grid.toRows)
private def box23791_12_gram41_left : Option (Grid 12) := box23791_12_gram41_leftRows.map Grid.ofRows
private theorem box23791_12_gram41_left_eq : splitChild? row23791Orientation.signs box23791_12_gram41_run64 0 0 0 7 (135550757129871) false = box23791_12_gram41_left := by decide +kernel

private def box23791_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram41_run64 0 0 0 7 (135550757129871) true).map Grid.toRows)
private def box23791_12_gram41_right : Option (Grid 12) := box23791_12_gram41_rightRows.map Grid.ofRows
private theorem box23791_12_gram41_right_eq : splitChild? row23791Orientation.signs box23791_12_gram41_run64 0 0 0 7 (135550757129871) true = box23791_12_gram41_right := by decide +kernel

private def box23791_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram41_left.bind (run row23791Orientation.signs 8 0x71b4b18484b242818471746187217120))).map Grid.toRows)
private def box23791_12_gram42_run0 : Option (Grid 12) := box23791_12_gram42_run0Rows.map Grid.ofRows
private theorem box23791_12_gram42_run0_eq : (box23791_12_gram41_left.bind (run row23791Orientation.signs 8 0x71b4b18484b242818471746187217120)) = box23791_12_gram42_run0 := by decide +kernel

private theorem box23791_12_gram42_run : box23791_12_gram41_left.bind (run row23791Orientation.signs 8 0x71b4b18484b242818471746187217120) = box23791_12_gram42_run0 :=
  box23791_12_gram42_run0_eq

def box23791_12_gram42 : Tree 12 := .close 8 0x71b4b18484b242818471746187217120
private theorem box23791_12_gram42_checked : box23791_12_gram42.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram42_run (by decide +kernel)

private def box23791_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram41_right.bind (run row23791Orientation.signs 18 0x764164707460764074a994a797a497537532948174816481406187217621732194607120))).map Grid.toRows)
private def box23791_12_gram43_run0 : Option (Grid 12) := box23791_12_gram43_run0Rows.map Grid.ofRows
private theorem box23791_12_gram43_run0_eq : (box23791_12_gram41_right.bind (run row23791Orientation.signs 18 0x764164707460764074a994a797a497537532948174816481406187217621732194607120)) = box23791_12_gram43_run0 := by decide +kernel

private theorem box23791_12_gram43_run : box23791_12_gram41_right.bind (run row23791Orientation.signs 18 0x764164707460764074a994a797a497537532948174816481406187217621732194607120) = box23791_12_gram43_run0 :=
  box23791_12_gram43_run0_eq

def box23791_12_gram43 : Tree 12 := .close 18 0x764164707460764074a994a797a497537532948174816481406187217621732194607120
private theorem box23791_12_gram43_checked : box23791_12_gram43.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram43_run (by decide +kernel)

def box23791_12_gram41 : Tree 12 := .split 79 0x94a771b4b18484b2b1827481648142817461b27384b2b38264814281b273975384b2b3829562916284b142519231b273b382b1829162873254814281826192319186b273b382b273b3829162853281329283b273b382b273b38282619231b273b38281328261b273b3829162813282619231b287918692839863873281328261632176206352615260527532813282618721732153215021732071203210 0 7 (135550757129871) box23791_12_gram42 box23791_12_gram43
private theorem box23791_12_gram41_checked : box23791_12_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram41_run box23791_12_gram41_left_eq box23791_12_gram41_right_eq box23791_12_gram42_checked box23791_12_gram43_checked

def box23791_12_gram39 : Tree 12 := .split 4 0x813282618132b287 1 2 (74040922521740) box23791_12_gram40 box23791_12_gram41
private theorem box23791_12_gram39_checked : box23791_12_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram39_run box23791_12_gram39_left_eq box23791_12_gram39_right_eq box23791_12_gram40_checked box23791_12_gram41_checked

private def box23791_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram38_right.bind (run row23791Orientation.signs 7 0x8132826181328261b28781328261))).map Grid.toRows)
private def box23791_12_gram44_run0 : Option (Grid 12) := box23791_12_gram44_run0Rows.map Grid.ofRows
private theorem box23791_12_gram44_run0_eq : (box23791_12_gram38_right.bind (run row23791Orientation.signs 7 0x8132826181328261b28781328261)) = box23791_12_gram44_run0 := by decide +kernel

private theorem box23791_12_gram44_run : box23791_12_gram38_right.bind (run row23791Orientation.signs 7 0x8132826181328261b28781328261) = box23791_12_gram44_run0 :=
  box23791_12_gram44_run0_eq

private def box23791_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram44_run0 0 0 1 2 (74040922521740) false).map Grid.toRows)
private def box23791_12_gram44_left : Option (Grid 12) := box23791_12_gram44_leftRows.map Grid.ofRows
private theorem box23791_12_gram44_left_eq : splitChild? row23791Orientation.signs box23791_12_gram44_run0 0 0 1 2 (74040922521740) false = box23791_12_gram44_left := by decide +kernel

private def box23791_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram44_run0 0 0 1 2 (74040922521740) true).map Grid.toRows)
private def box23791_12_gram44_right : Option (Grid 12) := box23791_12_gram44_rightRows.map Grid.ofRows
private theorem box23791_12_gram44_right_eq : splitChild? row23791Orientation.signs box23791_12_gram44_run0 0 0 1 2 (74040922521740) true = box23791_12_gram44_right := by decide +kernel

private def box23791_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram44_left.bind (run row23791Orientation.signs 32 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b79186a276b9839283b273986384b2b382813284b16481b27182617621642173217160216076207320631042b7b18260528132b271826132515021712061204210))).map Grid.toRows)
private def box23791_12_gram45_run0 : Option (Grid 12) := box23791_12_gram45_run0Rows.map Grid.ofRows
private theorem box23791_12_gram45_run0_eq : (box23791_12_gram44_left.bind (run row23791Orientation.signs 32 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b79186a276b9839283b273986384b2b382813284b16481b27182617621642173217160216076207320631042b7b18260528132b271826132515021712061204210)) = box23791_12_gram45_run0 := by decide +kernel

private def box23791_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram45_run0.bind (run row23791Orientation.signs 14 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b7))).map Grid.toRows)
private def box23791_12_gram45_run32 : Option (Grid 12) := box23791_12_gram45_run32Rows.map Grid.ofRows
private theorem box23791_12_gram45_run32_eq : (box23791_12_gram45_run0.bind (run row23791Orientation.signs 14 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b7)) = box23791_12_gram45_run32 := by decide +kernel

private theorem box23791_12_gram45_run : box23791_12_gram44_left.bind (run row23791Orientation.signs 46 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b79186a276b9839283b273986384b2b382813284b16481b27182617621642173217160216076207320631042b7b18260528132b271826132515021712061204210) = box23791_12_gram45_run32 :=
  run_from_eq row23791Orientation.signs 32 14 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b79186a276b9839283b273986384b2b382813284b16481b27182617621642173217160216076207320631042b7b18260528132b271826132515021712061204210 box23791_12_gram45_run0_eq (box23791_12_gram45_run32_eq)

def box23791_12_gram45 : Tree 12 := .close 46 0x21a7a2b4a1b471b4b18484b2ba92b982b182428174618261923142b79186a276b9839283b273986384b2b382813284b16481b27182617621642173217160216076207320631042b7b18260528132b271826132515021712061204210
private theorem box23791_12_gram45_checked : box23791_12_gram45.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram45_run (by decide +kernel)

private def box23791_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram44_right.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1548142818261923191869283b273b382b1829162853281328261923191869283b2739863b38263526152605275328132b2718261732153215021732071203210))).map Grid.toRows)
private def box23791_12_gram46_run0 : Option (Grid 12) := box23791_12_gram46_run0Rows.map Grid.ofRows
private theorem box23791_12_gram46_run0_eq : (box23791_12_gram44_right.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1548142818261923191869283b273b382b1829162853281328261923191869283b2739863b38263526152605275328132b2718261732153215021732071203210)) = box23791_12_gram46_run0 := by decide +kernel

private def box23791_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram46_run0.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1))).map Grid.toRows)
private def box23791_12_gram46_run32 : Option (Grid 12) := box23791_12_gram46_run32Rows.map Grid.ofRows
private theorem box23791_12_gram46_run32_eq : (box23791_12_gram46_run0.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1)) = box23791_12_gram46_run32 := by decide +kernel

private def box23791_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram46_run32.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b1829562916281329481748164814281408187618261))).map Grid.toRows)
private def box23791_12_gram46_run64 : Option (Grid 12) := box23791_12_gram46_run64Rows.map Grid.ofRows
private theorem box23791_12_gram46_run64_eq : (box23791_12_gram46_run32.bind (run row23791Orientation.signs 32 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b1829562916281329481748164814281408187618261)) = box23791_12_gram46_run64 := by decide +kernel

private def box23791_12_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram46_run64.bind (run row23791Orientation.signs 2 0x74a994a7))).map Grid.toRows)
private def box23791_12_gram46_run96 : Option (Grid 12) := box23791_12_gram46_run96Rows.map Grid.ofRows
private theorem box23791_12_gram46_run96_eq : (box23791_12_gram46_run64.bind (run row23791Orientation.signs 2 0x74a994a7)) = box23791_12_gram46_run96 := by decide +kernel

private theorem box23791_12_gram46_run : box23791_12_gram44_right.bind (run row23791Orientation.signs 98 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1548142818261923191869283b273b382b1829162853281328261923191869283b2739863b38263526152605275328132b2718261732153215021732071203210) = box23791_12_gram46_run96 :=
  run_from_eq row23791Orientation.signs 32 66 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1548142818261923191869283b273b382b1829162853281328261923191869283b2739863b38263526152605275328132b2718261732153215021732071203210 box23791_12_gram46_run0_eq (run_from_eq row23791Orientation.signs 32 34 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1 box23791_12_gram46_run32_eq (run_from_eq row23791Orientation.signs 32 2 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b1829562916281329481748164814281408187618261 box23791_12_gram46_run64_eq (box23791_12_gram46_run96_eq)))

def box23791_12_gram46 : Tree 12 := .close 98 0x74a994a7948697a4975384b29562648142817461923176216490946094a7918671b497a4b184b273975384b2b382b18295629162813294817481648142814081876182619431923190317621732171b4b1849283b27387b284b243b2b382b182916281328032748142818261806174519231872191869283b27384b2b3829162813284b1548142818261923191869283b273b382b1829162853281328261923191869283b2739863b38263526152605275328132b2718261732153215021732071203210
private theorem box23791_12_gram46_checked : box23791_12_gram46.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram46_run (by decide +kernel)

def box23791_12_gram44 : Tree 12 := .split 7 0x8132826181328261b28781328261 1 2 (74040922521740) box23791_12_gram45 box23791_12_gram46
private theorem box23791_12_gram44_checked : box23791_12_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram44_run box23791_12_gram44_left_eq box23791_12_gram44_right_eq box23791_12_gram45_checked box23791_12_gram46_checked

def box23791_12_gram38 : Tree 12 := .split 8 0x3210b184842121606052502161204210 0 7 (145985013243981) box23791_12_gram39 box23791_12_gram44
private theorem box23791_12_gram38_checked : box23791_12_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram38_run box23791_12_gram38_left_eq box23791_12_gram38_right_eq box23791_12_gram39_checked box23791_12_gram44_checked

private def box23791_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram37_right.bind (run row23791Orientation.signs 32 0x42518421b38254814281826181328561826180614251916032106152605285328132548182615321502121303210b287813282612130321061528732813273212130712032102130321021303210))).map Grid.toRows)
private def box23791_12_gram47_run0 : Option (Grid 12) := box23791_12_gram47_run0Rows.map Grid.ofRows
private theorem box23791_12_gram47_run0_eq : (box23791_12_gram37_right.bind (run row23791Orientation.signs 32 0x42518421b38254814281826181328561826180614251916032106152605285328132548182615321502121303210b287813282612130321061528732813273212130712032102130321021303210)) = box23791_12_gram47_run0 := by decide +kernel

private def box23791_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram47_run0.bind (run row23791Orientation.signs 7 0x42518421b3825481428182618132))).map Grid.toRows)
private def box23791_12_gram47_run32 : Option (Grid 12) := box23791_12_gram47_run32Rows.map Grid.ofRows
private theorem box23791_12_gram47_run32_eq : (box23791_12_gram47_run0.bind (run row23791Orientation.signs 7 0x42518421b3825481428182618132)) = box23791_12_gram47_run32 := by decide +kernel

private theorem box23791_12_gram47_run : box23791_12_gram37_right.bind (run row23791Orientation.signs 39 0x42518421b38254814281826181328561826180614251916032106152605285328132548182615321502121303210b287813282612130321061528732813273212130712032102130321021303210) = box23791_12_gram47_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0x42518421b38254814281826181328561826180614251916032106152605285328132548182615321502121303210b287813282612130321061528732813273212130712032102130321021303210 box23791_12_gram47_run0_eq (box23791_12_gram47_run32_eq)

private def box23791_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram47_run32 0 0 0 7 (145985013243981) false).map Grid.toRows)
private def box23791_12_gram47_left : Option (Grid 12) := box23791_12_gram47_leftRows.map Grid.ofRows
private theorem box23791_12_gram47_left_eq : splitChild? row23791Orientation.signs box23791_12_gram47_run32 0 0 0 7 (145985013243981) false = box23791_12_gram47_left := by decide +kernel

private def box23791_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram47_run32 0 0 0 7 (145985013243981) true).map Grid.toRows)
private def box23791_12_gram47_right : Option (Grid 12) := box23791_12_gram47_rightRows.map Grid.ofRows
private theorem box23791_12_gram47_right_eq : splitChild? row23791Orientation.signs box23791_12_gram47_run32 0 0 0 7 (145985013243981) true = box23791_12_gram47_right := by decide +kernel

private def box23791_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram47_left.bind (run row23791Orientation.signs 6 0xb382b2878732872173207120))).map Grid.toRows)
private def box23791_12_gram48_run0 : Option (Grid 12) := box23791_12_gram48_run0Rows.map Grid.ofRows
private theorem box23791_12_gram48_run0_eq : (box23791_12_gram47_left.bind (run row23791Orientation.signs 6 0xb382b2878732872173207120)) = box23791_12_gram48_run0 := by decide +kernel

private theorem box23791_12_gram48_run : box23791_12_gram47_left.bind (run row23791Orientation.signs 6 0xb382b2878732872173207120) = box23791_12_gram48_run0 :=
  box23791_12_gram48_run0_eq

private def box23791_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram48_run0 0 0 0 7 (135550757129871) false).map Grid.toRows)
private def box23791_12_gram48_left : Option (Grid 12) := box23791_12_gram48_leftRows.map Grid.ofRows
private theorem box23791_12_gram48_left_eq : splitChild? row23791Orientation.signs box23791_12_gram48_run0 0 0 0 7 (135550757129871) false = box23791_12_gram48_left := by decide +kernel

private def box23791_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram48_run0 0 0 0 7 (135550757129871) true).map Grid.toRows)
private def box23791_12_gram48_right : Option (Grid 12) := box23791_12_gram48_rightRows.map Grid.ofRows
private theorem box23791_12_gram48_right_eq : splitChild? row23791Orientation.signs box23791_12_gram48_run0 0 0 0 7 (135550757129871) true = box23791_12_gram48_right := by decide +kernel

private def box23791_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram48_left.bind (run row23791Orientation.signs 27 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2877532872173217120))).map Grid.toRows)
private def box23791_12_gram49_run0 : Option (Grid 12) := box23791_12_gram49_run0Rows.map Grid.ofRows
private theorem box23791_12_gram49_run0_eq : (box23791_12_gram48_left.bind (run row23791Orientation.signs 27 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2877532872173217120)) = box23791_12_gram49_run0 := by decide +kernel

private theorem box23791_12_gram49_run : box23791_12_gram48_left.bind (run row23791Orientation.signs 27 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2877532872173217120) = box23791_12_gram49_run0 :=
  box23791_12_gram49_run0_eq

private def box23791_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram49_run0 0 0 1 2 (96288569879545) false).map Grid.toRows)
private def box23791_12_gram49_left : Option (Grid 12) := box23791_12_gram49_leftRows.map Grid.ofRows
private theorem box23791_12_gram49_left_eq : splitChild? row23791Orientation.signs box23791_12_gram49_run0 0 0 1 2 (96288569879545) false = box23791_12_gram49_left := by decide +kernel

private def box23791_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram49_run0 0 0 1 2 (96288569879545) true).map Grid.toRows)
private def box23791_12_gram49_right : Option (Grid 12) := box23791_12_gram49_rightRows.map Grid.ofRows
private theorem box23791_12_gram49_right_eq : splitChild? row23791Orientation.signs box23791_12_gram49_run0 0 0 1 2 (96288569879545) true = box23791_12_gram49_right := by decide +kernel

private def box23791_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram49_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b68164816471826174517621649094a771b4b1849083b2739863975384b2b182635261526052753281326481826174514251842173215321502171203210))).map Grid.toRows)
private def box23791_12_gram50_run0 : Option (Grid 12) := box23791_12_gram50_run0Rows.map Grid.ofRows
private theorem box23791_12_gram50_run0_eq : (box23791_12_gram49_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b68164816471826174517621649094a771b4b1849083b2739863975384b2b182635261526052753281326481826174514251842173215321502171203210)) = box23791_12_gram50_run0 := by decide +kernel

private def box23791_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram50_run0.bind (run row23791Orientation.signs 2 0x71b4b164))).map Grid.toRows)
private def box23791_12_gram50_run32 : Option (Grid 12) := box23791_12_gram50_run32Rows.map Grid.ofRows
private theorem box23791_12_gram50_run32_eq : (box23791_12_gram50_run0.bind (run row23791Orientation.signs 2 0x71b4b164)) = box23791_12_gram50_run32 := by decide +kernel

private theorem box23791_12_gram50_run : box23791_12_gram49_left.bind (run row23791Orientation.signs 34 0x71b4b164b182b68164816471826174517621649094a771b4b1849083b2739863975384b2b182635261526052753281326481826174514251842173215321502171203210) = box23791_12_gram50_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x71b4b164b182b68164816471826174517621649094a771b4b1849083b2739863975384b2b182635261526052753281326481826174514251842173215321502171203210 box23791_12_gram50_run0_eq (box23791_12_gram50_run32_eq)

def box23791_12_gram50 : Tree 12 := .close 34 0x71b4b164b182b68164816471826174517621649094a771b4b1849083b2739863975384b2b182635261526052753281326481826174514251842173215321502171203210
private theorem box23791_12_gram50_checked : box23791_12_gram50.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram50_run (by decide +kernel)

private def box23791_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram49_right.bind (run row23791Orientation.signs 32 0x71b4b164b1828132b6816481647182616490213076207120321094a7b184b273975384b2b3826152605281326481428182617451425173215021213071203210))).map Grid.toRows)
private def box23791_12_gram51_run0 : Option (Grid 12) := box23791_12_gram51_run0Rows.map Grid.ofRows
private theorem box23791_12_gram51_run0_eq : (box23791_12_gram49_right.bind (run row23791Orientation.signs 32 0x71b4b164b1828132b6816481647182616490213076207120321094a7b184b273975384b2b3826152605281326481428182617451425173215021213071203210)) = box23791_12_gram51_run0 := by decide +kernel

private theorem box23791_12_gram51_run : box23791_12_gram49_right.bind (run row23791Orientation.signs 32 0x71b4b164b1828132b6816481647182616490213076207120321094a7b184b273975384b2b3826152605281326481428182617451425173215021213071203210) = box23791_12_gram51_run0 :=
  box23791_12_gram51_run0_eq

def box23791_12_gram51 : Tree 12 := .close 32 0x71b4b164b1828132b6816481647182616490213076207120321094a7b184b273975384b2b3826152605281326481428182617451425173215021213071203210
private theorem box23791_12_gram51_checked : box23791_12_gram51.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram51_run (by decide +kernel)

def box23791_12_gram49 : Tree 12 := .split 27 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2877532872173217120 1 2 (96288569879545) box23791_12_gram50 box23791_12_gram51
private theorem box23791_12_gram49_checked : box23791_12_gram49.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram49_run box23791_12_gram49_left_eq box23791_12_gram49_right_eq box23791_12_gram50_checked box23791_12_gram51_checked

private def box23791_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram48_right.bind (run row23791Orientation.signs 32 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2b1327481648142814061943171b4b184b27384b243b2b382b182748164814281b27384b2b382b273b382b273b3827451b2739753873275328721732173207120))).map Grid.toRows)
private def box23791_12_gram52_run0 : Option (Grid 12) := box23791_12_gram52_run0Rows.map Grid.ofRows
private theorem box23791_12_gram52_run0_eq : (box23791_12_gram48_right.bind (run row23791Orientation.signs 32 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2b1327481648142814061943171b4b184b27384b243b2b382b182748164814281b27384b2b382b273b382b273b3827451b2739753873275328721732173207120)) = box23791_12_gram52_run0 := by decide +kernel

private def box23791_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram52_run0.bind (run row23791Orientation.signs 18 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2))).map Grid.toRows)
private def box23791_12_gram52_run32 : Option (Grid 12) := box23791_12_gram52_run32Rows.map Grid.ofRows
private theorem box23791_12_gram52_run32_eq : (box23791_12_gram52_run0.bind (run row23791Orientation.signs 18 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2)) = box23791_12_gram52_run32 := by decide +kernel

private theorem box23791_12_gram52_run : box23791_12_gram48_right.bind (run row23791Orientation.signs 50 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2b1327481648142814061943171b4b184b27384b243b2b382b182748164814281b27384b2b382b273b382b273b3827451b2739753873275328721732173207120) = box23791_12_gram52_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2b1327481648142814061943171b4b184b27384b243b2b382b182748164814281b27384b2b382b273b382b273b3827451b2739753873275328721732173207120 box23791_12_gram52_run0_eq (box23791_12_gram52_run32_eq)

def box23791_12_gram52 : Tree 12 := .close 50 0x94a79486987597a4986384b2635264814281746176216490946094a771b497a4b18484b2b1327481648142814061943171b4b184b27384b243b2b382b182748164814281b27384b2b382b273b382b273b3827451b2739753873275328721732173207120
private theorem box23791_12_gram52_checked : box23791_12_gram52.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram52_run (by decide +kernel)

def box23791_12_gram48 : Tree 12 := .split 6 0xb382b2878732872173207120 0 7 (135550757129871) box23791_12_gram49 box23791_12_gram52
private theorem box23791_12_gram48_checked : box23791_12_gram48.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram48_run box23791_12_gram48_left_eq box23791_12_gram48_right_eq box23791_12_gram49_checked box23791_12_gram52_checked

private def box23791_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram47_right.bind (run row23791Orientation.signs 32 0x74a994a797a4746176216490946094a771b497a4b184b132748164814061946084b264814281b27387b284b2b3824281b27384b2b382b273b382b273b382b273975387327532732173207120))).map Grid.toRows)
private def box23791_12_gram53_run0 : Option (Grid 12) := box23791_12_gram53_run0Rows.map Grid.ofRows
private theorem box23791_12_gram53_run0_eq : (box23791_12_gram47_right.bind (run row23791Orientation.signs 32 0x74a994a797a4746176216490946094a771b497a4b184b132748164814061946084b264814281b27387b284b2b3824281b27384b2b382b273b382b273b382b273975387327532732173207120)) = box23791_12_gram53_run0 := by decide +kernel

private def box23791_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram53_run0.bind (run row23791Orientation.signs 6 0x74a994a797a4746176216490))).map Grid.toRows)
private def box23791_12_gram53_run32 : Option (Grid 12) := box23791_12_gram53_run32Rows.map Grid.ofRows
private theorem box23791_12_gram53_run32_eq : (box23791_12_gram53_run0.bind (run row23791Orientation.signs 6 0x74a994a797a4746176216490)) = box23791_12_gram53_run32 := by decide +kernel

private theorem box23791_12_gram53_run : box23791_12_gram47_right.bind (run row23791Orientation.signs 38 0x74a994a797a4746176216490946094a771b497a4b184b132748164814061946084b264814281b27387b284b2b3824281b27384b2b382b273b382b273b382b273975387327532732173207120) = box23791_12_gram53_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0x74a994a797a4746176216490946094a771b497a4b184b132748164814061946084b264814281b27387b284b2b3824281b27384b2b382b273b382b273b382b273975387327532732173207120 box23791_12_gram53_run0_eq (box23791_12_gram53_run32_eq)

def box23791_12_gram53 : Tree 12 := .close 38 0x74a994a797a4746176216490946094a771b497a4b184b132748164814061946084b264814281b27387b284b2b3824281b27384b2b382b273b382b273b382b273975387327532732173207120
private theorem box23791_12_gram53_checked : box23791_12_gram53.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram53_run (by decide +kernel)

def box23791_12_gram47 : Tree 12 := .split 39 0x42518421b38254814281826181328561826180614251916032106152605285328132548182615321502121303210b287813282612130321061528732813273212130712032102130321021303210 0 7 (145985013243981) box23791_12_gram48 box23791_12_gram53
private theorem box23791_12_gram47_checked : box23791_12_gram47.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram47_run box23791_12_gram47_left_eq box23791_12_gram47_right_eq box23791_12_gram48_checked box23791_12_gram53_checked

def box23791_12_gram37 : Tree 12 := .split 0 0x0 1 2 (86989327729276) box23791_12_gram38 box23791_12_gram47
theorem box23791_12_gram37_checked : box23791_12_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram37_run box23791_12_gram37_left_eq box23791_12_gram37_right_eq box23791_12_gram38_checked box23791_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
