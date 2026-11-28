module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

/-! # Gram checks for row 27919 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_1_gram58_run : box27919_1_gram28_right.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram28_right :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram28_right

private def box27919_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram28_right 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27919_1_gram58_left : Option (Grid 12) := box27919_1_gram58_leftRows.map Grid.ofRows
private theorem box27919_1_gram58_left_eq : splitChild? row27919Orientation.signs box27919_1_gram28_right 0 0 1 7 (-85872992000668) false = box27919_1_gram58_left := by decide +kernel

private def box27919_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram28_right 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27919_1_gram58_right : Option (Grid 12) := box27919_1_gram58_rightRows.map Grid.ofRows
private theorem box27919_1_gram58_right_eq : splitChild? row27919Orientation.signs box27919_1_gram28_right 0 0 1 7 (-85872992000668) true = box27919_1_gram58_right := by decide +kernel

private def box27919_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram58_left.bind (run row27919Orientation.signs 3 0x854154713271))).map Grid.toRows)
private def box27919_1_gram59_run0 : Option (Grid 12) := box27919_1_gram59_run0Rows.map Grid.ofRows
private theorem box27919_1_gram59_run0_eq : (box27919_1_gram58_left.bind (run row27919Orientation.signs 3 0x854154713271)) = box27919_1_gram59_run0 := by decide +kernel

private theorem box27919_1_gram59_run : box27919_1_gram58_left.bind (run row27919Orientation.signs 3 0x854154713271) = box27919_1_gram59_run0 :=
  box27919_1_gram59_run0_eq

private def box27919_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram59_run0 0 0 3 7 (85872992000666) false).map Grid.toRows)
private def box27919_1_gram59_left : Option (Grid 12) := box27919_1_gram59_leftRows.map Grid.ofRows
private theorem box27919_1_gram59_left_eq : splitChild? row27919Orientation.signs box27919_1_gram59_run0 0 0 3 7 (85872992000666) false = box27919_1_gram59_left := by decide +kernel

private def box27919_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram59_run0 0 0 3 7 (85872992000666) true).map Grid.toRows)
private def box27919_1_gram59_right : Option (Grid 12) := box27919_1_gram59_rightRows.map Grid.ofRows
private theorem box27919_1_gram59_right_eq : splitChild? row27919Orientation.signs box27919_1_gram59_run0 0 0 3 7 (85872992000666) true = box27919_1_gram59_right := by decide +kernel

private theorem box27919_1_gram60_run : box27919_1_gram59_left.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram59_left :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram59_left

private def box27919_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram59_left 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27919_1_gram60_left : Option (Grid 12) := box27919_1_gram60_leftRows.map Grid.ofRows
private theorem box27919_1_gram60_left_eq : splitChild? row27919Orientation.signs box27919_1_gram59_left 0 0 1 7 (-97738368295839) false = box27919_1_gram60_left := by decide +kernel

private def box27919_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram59_left 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27919_1_gram60_right : Option (Grid 12) := box27919_1_gram60_rightRows.map Grid.ofRows
private theorem box27919_1_gram60_right_eq : splitChild? row27919Orientation.signs box27919_1_gram59_left 0 0 1 7 (-97738368295839) true = box27919_1_gram60_right := by decide +kernel

private def box27919_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram60_left.bind (run row27919Orientation.signs 20 0x9152528785738273925385415341321097834371213032104375b1752173b7815471537182713271))).map Grid.toRows)
private def box27919_1_gram61_run0 : Option (Grid 12) := box27919_1_gram61_run0Rows.map Grid.ofRows
private theorem box27919_1_gram61_run0_eq : (box27919_1_gram60_left.bind (run row27919Orientation.signs 20 0x9152528785738273925385415341321097834371213032104375b1752173b7815471537182713271)) = box27919_1_gram61_run0 := by decide +kernel

private theorem box27919_1_gram61_run : box27919_1_gram60_left.bind (run row27919Orientation.signs 20 0x9152528785738273925385415341321097834371213032104375b1752173b7815471537182713271) = box27919_1_gram61_run0 :=
  box27919_1_gram61_run0_eq

private def box27919_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram61_run0 0 0 3 7 (74007615705495) false).map Grid.toRows)
private def box27919_1_gram61_left : Option (Grid 12) := box27919_1_gram61_leftRows.map Grid.ofRows
private theorem box27919_1_gram61_left_eq : splitChild? row27919Orientation.signs box27919_1_gram61_run0 0 0 3 7 (74007615705495) false = box27919_1_gram61_left := by decide +kernel

private def box27919_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram61_run0 0 0 3 7 (74007615705495) true).map Grid.toRows)
private def box27919_1_gram61_right : Option (Grid 12) := box27919_1_gram61_rightRows.map Grid.ofRows
private theorem box27919_1_gram61_right_eq : splitChild? row27919Orientation.signs box27919_1_gram61_run0 0 0 3 7 (74007615705495) true = box27919_1_gram61_right := by decide +kernel

private def box27919_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram61_left.bind (run row27919Orientation.signs 23 0x40a990a4a062a29560849453a2539253a5438471a54153414031a394a19491738173907380739753945343717031))).map Grid.toRows)
private def box27919_1_gram62_run0 : Option (Grid 12) := box27919_1_gram62_run0Rows.map Grid.ofRows
private theorem box27919_1_gram62_run0_eq : (box27919_1_gram61_left.bind (run row27919Orientation.signs 23 0x40a990a4a062a29560849453a2539253a5438471a54153414031a394a19491738173907380739753945343717031)) = box27919_1_gram62_run0 := by decide +kernel

private theorem box27919_1_gram62_run : box27919_1_gram61_left.bind (run row27919Orientation.signs 23 0x40a990a4a062a29560849453a2539253a5438471a54153414031a394a19491738173907380739753945343717031) = box27919_1_gram62_run0 :=
  box27919_1_gram62_run0_eq

def box27919_1_gram62 : Tree 12 := .close 23 0x40a990a4a062a29560849453a2539253a5438471a54153414031a394a19491738173907380739753945343717031
private theorem box27919_1_gram62_checked : box27919_1_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram61_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram62_run (by decide +kernel)

private def box27919_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram61_right.bind (run row27919Orientation.signs 26 0x52b665a3a543a5326320321063a9a39560848073a543b2818471a5412130a394a194827352739173817397539453437132717031))).map Grid.toRows)
private def box27919_1_gram63_run0 : Option (Grid 12) := box27919_1_gram63_run0Rows.map Grid.ofRows
private theorem box27919_1_gram63_run0_eq : (box27919_1_gram61_right.bind (run row27919Orientation.signs 26 0x52b665a3a543a5326320321063a9a39560848073a543b2818471a5412130a394a194827352739173817397539453437132717031)) = box27919_1_gram63_run0 := by decide +kernel

private theorem box27919_1_gram63_run : box27919_1_gram61_right.bind (run row27919Orientation.signs 26 0x52b665a3a543a5326320321063a9a39560848073a543b2818471a5412130a394a194827352739173817397539453437132717031) = box27919_1_gram63_run0 :=
  box27919_1_gram63_run0_eq

def box27919_1_gram63 : Tree 12 := .close 26 0x52b665a3a543a5326320321063a9a39560848073a543b2818471a5412130a394a194827352739173817397539453437132717031
private theorem box27919_1_gram63_checked : box27919_1_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram63_run (by decide +kernel)

def box27919_1_gram61 : Tree 12 := .split 20 0x9152528785738273925385415341321097834371213032104375b1752173b7815471537182713271 3 7 (74007615705495) box27919_1_gram62 box27919_1_gram63
private theorem box27919_1_gram61_checked : box27919_1_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram60_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram61_run box27919_1_gram61_left_eq box27919_1_gram61_right_eq box27919_1_gram62_checked box27919_1_gram63_checked

private def box27919_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram60_right.bind (run row27919Orientation.signs 11 0x53419840978394534371403143758073547153717031))).map Grid.toRows)
private def box27919_1_gram64_run0 : Option (Grid 12) := box27919_1_gram64_run0Rows.map Grid.ofRows
private theorem box27919_1_gram64_run0_eq : (box27919_1_gram60_right.bind (run row27919Orientation.signs 11 0x53419840978394534371403143758073547153717031)) = box27919_1_gram64_run0 := by decide +kernel

private theorem box27919_1_gram64_run : box27919_1_gram60_right.bind (run row27919Orientation.signs 11 0x53419840978394534371403143758073547153717031) = box27919_1_gram64_run0 :=
  box27919_1_gram64_run0_eq

private def box27919_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram64_run0 0 0 3 7 (74007615705495) false).map Grid.toRows)
private def box27919_1_gram64_left : Option (Grid 12) := box27919_1_gram64_leftRows.map Grid.ofRows
private theorem box27919_1_gram64_left_eq : splitChild? row27919Orientation.signs box27919_1_gram64_run0 0 0 3 7 (74007615705495) false = box27919_1_gram64_left := by decide +kernel

private def box27919_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram64_run0 0 0 3 7 (74007615705495) true).map Grid.toRows)
private def box27919_1_gram64_right : Option (Grid 12) := box27919_1_gram64_rightRows.map Grid.ofRows
private theorem box27919_1_gram64_right_eq : splitChild? row27919Orientation.signs box27919_1_gram64_run0 0 0 3 7 (74007615705495) true = box27919_1_gram64_right := by decide +kernel

private def box27919_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram64_left.bind (run row27919Orientation.signs 23 0xa95395a2a352a532a231213032a5a395a574a17452739253a79153413270a1945273917397539453437170313270))).map Grid.toRows)
private def box27919_1_gram65_run0 : Option (Grid 12) := box27919_1_gram65_run0Rows.map Grid.ofRows
private theorem box27919_1_gram65_run0_eq : (box27919_1_gram64_left.bind (run row27919Orientation.signs 23 0xa95395a2a352a532a231213032a5a395a574a17452739253a79153413270a1945273917397539453437170313270)) = box27919_1_gram65_run0 := by decide +kernel

private theorem box27919_1_gram65_run : box27919_1_gram64_left.bind (run row27919Orientation.signs 23 0xa95395a2a352a532a231213032a5a395a574a17452739253a79153413270a1945273917397539453437170313270) = box27919_1_gram65_run0 :=
  box27919_1_gram65_run0_eq

def box27919_1_gram65 : Tree 12 := .close 23 0xa95395a2a352a532a231213032a5a395a574a17452739253a79153413270a1945273917397539453437170313270
private theorem box27919_1_gram65_checked : box27919_1_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram65_run (by decide +kernel)

private def box27919_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram64_right.bind (run row27919Orientation.signs 32 0x521052a950a992a5a0959253a543a062a5323210a395a2955273a2539253a5432180a395a3946084a5748273a79184718271534140313270a19497839873917381739073807397539453437132717031))).map Grid.toRows)
private def box27919_1_gram66_run0 : Option (Grid 12) := box27919_1_gram66_run0Rows.map Grid.ofRows
private theorem box27919_1_gram66_run0_eq : (box27919_1_gram64_right.bind (run row27919Orientation.signs 32 0x521052a950a992a5a0959253a543a062a5323210a395a2955273a2539253a5432180a395a3946084a5748273a79184718271534140313270a19497839873917381739073807397539453437132717031)) = box27919_1_gram66_run0 := by decide +kernel

private def box27919_1_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram66_run0.bind (run row27919Orientation.signs 8 0x521052a950a992a5a0959253a543a062))).map Grid.toRows)
private def box27919_1_gram66_run32 : Option (Grid 12) := box27919_1_gram66_run32Rows.map Grid.ofRows
private theorem box27919_1_gram66_run32_eq : (box27919_1_gram66_run0.bind (run row27919Orientation.signs 8 0x521052a950a992a5a0959253a543a062)) = box27919_1_gram66_run32 := by decide +kernel

private theorem box27919_1_gram66_run : box27919_1_gram64_right.bind (run row27919Orientation.signs 40 0x521052a950a992a5a0959253a543a062a5323210a395a2955273a2539253a5432180a395a3946084a5748273a79184718271534140313270a19497839873917381739073807397539453437132717031) = box27919_1_gram66_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x521052a950a992a5a0959253a543a062a5323210a395a2955273a2539253a5432180a395a3946084a5748273a79184718271534140313270a19497839873917381739073807397539453437132717031 box27919_1_gram66_run0_eq (box27919_1_gram66_run32_eq)

def box27919_1_gram66 : Tree 12 := .close 40 0x521052a950a992a5a0959253a543a062a5323210a395a2955273a2539253a5432180a395a3946084a5748273a79184718271534140313270a19497839873917381739073807397539453437132717031
private theorem box27919_1_gram66_checked : box27919_1_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram66_run (by decide +kernel)

def box27919_1_gram64 : Tree 12 := .split 11 0x53419840978394534371403143758073547153717031 3 7 (74007615705495) box27919_1_gram65 box27919_1_gram66
private theorem box27919_1_gram64_checked : box27919_1_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram64_run box27919_1_gram64_left_eq box27919_1_gram64_right_eq box27919_1_gram65_checked box27919_1_gram66_checked

def box27919_1_gram60 : Tree 12 := .split 0 0x0 1 7 (-97738368295839) box27919_1_gram61 box27919_1_gram64
private theorem box27919_1_gram60_checked : box27919_1_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram60_run box27919_1_gram60_left_eq box27919_1_gram60_right_eq box27919_1_gram61_checked box27919_1_gram64_checked

private def box27919_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram59_right.bind (run row27919Orientation.signs 15 0x703232105321213032106152527121303210213032102130321021303271))).map Grid.toRows)
private def box27919_1_gram67_run0 : Option (Grid 12) := box27919_1_gram67_run0Rows.map Grid.ofRows
private theorem box27919_1_gram67_run0_eq : (box27919_1_gram59_right.bind (run row27919Orientation.signs 15 0x703232105321213032106152527121303210213032102130321021303271)) = box27919_1_gram67_run0 := by decide +kernel

private theorem box27919_1_gram67_run : box27919_1_gram59_right.bind (run row27919Orientation.signs 15 0x703232105321213032106152527121303210213032102130321021303271) = box27919_1_gram67_run0 :=
  box27919_1_gram67_run0_eq

private def box27919_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram67_run0 0 0 3 7 (97738368295837) false).map Grid.toRows)
private def box27919_1_gram67_left : Option (Grid 12) := box27919_1_gram67_leftRows.map Grid.ofRows
private theorem box27919_1_gram67_left_eq : splitChild? row27919Orientation.signs box27919_1_gram67_run0 0 0 3 7 (97738368295837) false = box27919_1_gram67_left := by decide +kernel

private def box27919_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram67_run0 0 0 3 7 (97738368295837) true).map Grid.toRows)
private def box27919_1_gram67_right : Option (Grid 12) := box27919_1_gram67_rightRows.map Grid.ofRows
private theorem box27919_1_gram67_right_eq : splitChild? row27919Orientation.signs box27919_1_gram67_run0 0 0 3 7 (97738368295837) true = box27919_1_gram67_right := by decide +kernel

private def box27919_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram67_left.bind (run row27919Orientation.signs 8 0x63206084408181328573827380737031))).map Grid.toRows)
private def box27919_1_gram68_run0 : Option (Grid 12) := box27919_1_gram68_run0Rows.map Grid.ofRows
private theorem box27919_1_gram68_run0_eq : (box27919_1_gram67_left.bind (run row27919Orientation.signs 8 0x63206084408181328573827380737031)) = box27919_1_gram68_run0 := by decide +kernel

private theorem box27919_1_gram68_run : box27919_1_gram67_left.bind (run row27919Orientation.signs 8 0x63206084408181328573827380737031) = box27919_1_gram68_run0 :=
  box27919_1_gram68_run0_eq

private def box27919_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram68_run0 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27919_1_gram68_left : Option (Grid 12) := box27919_1_gram68_leftRows.map Grid.ofRows
private theorem box27919_1_gram68_left_eq : splitChild? row27919Orientation.signs box27919_1_gram68_run0 0 0 1 7 (-97738368295839) false = box27919_1_gram68_left := by decide +kernel

private def box27919_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram68_run0 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27919_1_gram68_right : Option (Grid 12) := box27919_1_gram68_rightRows.map Grid.ofRows
private theorem box27919_1_gram68_right_eq : splitChild? row27919Orientation.signs box27919_1_gram68_run0 0 0 1 7 (-97738368295839) true = box27919_1_gram68_right := by decide +kernel

private def box27919_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram68_left.bind (run row27919Orientation.signs 30 0x7063765365826382608280626352853280327032527185418621532121306320321061b5608482736173217380736582813254718271527132717031))).map Grid.toRows)
private def box27919_1_gram69_run0 : Option (Grid 12) := box27919_1_gram69_run0Rows.map Grid.ofRows
private theorem box27919_1_gram69_run0_eq : (box27919_1_gram68_left.bind (run row27919Orientation.signs 30 0x7063765365826382608280626352853280327032527185418621532121306320321061b5608482736173217380736582813254718271527132717031)) = box27919_1_gram69_run0 := by decide +kernel

private theorem box27919_1_gram69_run : box27919_1_gram68_left.bind (run row27919Orientation.signs 30 0x7063765365826382608280626352853280327032527185418621532121306320321061b5608482736173217380736582813254718271527132717031) = box27919_1_gram69_run0 :=
  box27919_1_gram69_run0_eq

def box27919_1_gram69 : Tree 12 := .close 30 0x7063765365826382608280626352853280327032527185418621532121306320321061b5608482736173217380736582813254718271527132717031
private theorem box27919_1_gram69_checked : box27919_1_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram69_run (by decide +kernel)

private def box27919_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram68_right.bind (run row27919Orientation.signs 8 0x21b66182b281b1756184b78184718173))).map Grid.toRows)
private def box27919_1_gram70_run0 : Option (Grid 12) := box27919_1_gram70_run0Rows.map Grid.ofRows
private theorem box27919_1_gram70_run0_eq : (box27919_1_gram68_right.bind (run row27919Orientation.signs 8 0x21b66182b281b1756184b78184718173)) = box27919_1_gram70_run0 := by decide +kernel

private theorem box27919_1_gram70_run : box27919_1_gram68_right.bind (run row27919Orientation.signs 8 0x21b66182b281b1756184b78184718173) = box27919_1_gram70_run0 :=
  box27919_1_gram70_run0_eq

def box27919_1_gram70 : Tree 12 := .close 8 0x21b66182b281b1756184b78184718173
private theorem box27919_1_gram70_checked : box27919_1_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram70_run (by decide +kernel)

def box27919_1_gram68 : Tree 12 := .split 8 0x63206084408181328573827380737031 1 7 (-97738368295839) box27919_1_gram69 box27919_1_gram70
private theorem box27919_1_gram68_checked : box27919_1_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram67_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram68_run box27919_1_gram68_left_eq box27919_1_gram68_right_eq box27919_1_gram69_checked box27919_1_gram70_checked

private def box27919_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram67_right.bind (run row27919Orientation.signs 10 0x2163638261822130632060848273807332717031))).map Grid.toRows)
private def box27919_1_gram71_run0 : Option (Grid 12) := box27919_1_gram71_run0Rows.map Grid.ofRows
private theorem box27919_1_gram71_run0_eq : (box27919_1_gram67_right.bind (run row27919Orientation.signs 10 0x2163638261822130632060848273807332717031)) = box27919_1_gram71_run0 := by decide +kernel

private theorem box27919_1_gram71_run : box27919_1_gram67_right.bind (run row27919Orientation.signs 10 0x2163638261822130632060848273807332717031) = box27919_1_gram71_run0 :=
  box27919_1_gram71_run0_eq

def box27919_1_gram71 : Tree 12 := .close 10 0x2163638261822130632060848273807332717031
private theorem box27919_1_gram71_checked : box27919_1_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram71_run (by decide +kernel)

def box27919_1_gram67 : Tree 12 := .split 15 0x703232105321213032106152527121303210213032102130321021303271 3 7 (97738368295837) box27919_1_gram68 box27919_1_gram71
private theorem box27919_1_gram67_checked : box27919_1_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram67_run box27919_1_gram67_left_eq box27919_1_gram67_right_eq box27919_1_gram68_checked box27919_1_gram71_checked

def box27919_1_gram59 : Tree 12 := .split 3 0x854154713271 3 7 (85872992000666) box27919_1_gram60 box27919_1_gram67
private theorem box27919_1_gram59_checked : box27919_1_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram59_run box27919_1_gram59_left_eq box27919_1_gram59_right_eq box27919_1_gram60_checked box27919_1_gram67_checked

private def box27919_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram58_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_1_gram72_run0 : Option (Grid 12) := box27919_1_gram72_run0Rows.map Grid.ofRows
private theorem box27919_1_gram72_run0_eq : (box27919_1_gram58_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_1_gram72_run0 := by decide +kernel

private theorem box27919_1_gram72_run : box27919_1_gram58_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_1_gram72_run0 :=
  box27919_1_gram72_run0_eq

private def box27919_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram72_run0 0 0 3 7 (85872992000666) false).map Grid.toRows)
private def box27919_1_gram72_left : Option (Grid 12) := box27919_1_gram72_leftRows.map Grid.ofRows
private theorem box27919_1_gram72_left_eq : splitChild? row27919Orientation.signs box27919_1_gram72_run0 0 0 3 7 (85872992000666) false = box27919_1_gram72_left := by decide +kernel

private def box27919_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram72_run0 0 0 3 7 (85872992000666) true).map Grid.toRows)
private def box27919_1_gram72_right : Option (Grid 12) := box27919_1_gram72_rightRows.map Grid.ofRows
private theorem box27919_1_gram72_right_eq : splitChild? row27919Orientation.signs box27919_1_gram72_run0 0 0 3 7 (85872992000666) true = box27919_1_gram72_right := by decide +kernel

private def box27919_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram72_left.bind (run row27919Orientation.signs 4 0x9475437597839753))).map Grid.toRows)
private def box27919_1_gram73_run0 : Option (Grid 12) := box27919_1_gram73_run0Rows.map Grid.ofRows
private theorem box27919_1_gram73_run0_eq : (box27919_1_gram72_left.bind (run row27919Orientation.signs 4 0x9475437597839753)) = box27919_1_gram73_run0 := by decide +kernel

private theorem box27919_1_gram73_run : box27919_1_gram72_left.bind (run row27919Orientation.signs 4 0x9475437597839753) = box27919_1_gram73_run0 :=
  box27919_1_gram73_run0_eq

private def box27919_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram73_run0 0 0 1 7 (-74007615705497) false).map Grid.toRows)
private def box27919_1_gram73_left : Option (Grid 12) := box27919_1_gram73_leftRows.map Grid.ofRows
private theorem box27919_1_gram73_left_eq : splitChild? row27919Orientation.signs box27919_1_gram73_run0 0 0 1 7 (-74007615705497) false = box27919_1_gram73_left := by decide +kernel

private def box27919_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram73_run0 0 0 1 7 (-74007615705497) true).map Grid.toRows)
private def box27919_1_gram73_right : Option (Grid 12) := box27919_1_gram73_rightRows.map Grid.ofRows
private theorem box27919_1_gram73_right_eq : splitChild? row27919Orientation.signs box27919_1_gram73_run0 0 0 1 7 (-74007615705497) true = box27919_1_gram73_right := by decide +kernel

private def box27919_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram73_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031))).map Grid.toRows)
private def box27919_1_gram74_run0 : Option (Grid 12) := box27919_1_gram74_run0Rows.map Grid.ofRows
private theorem box27919_1_gram74_run0_eq : (box27919_1_gram73_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031)) = box27919_1_gram74_run0 := by decide +kernel

private theorem box27919_1_gram74_run : box27919_1_gram73_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031) = box27919_1_gram74_run0 :=
  box27919_1_gram74_run0_eq

private def box27919_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram74_run0 0 0 3 7 (74007615705495) false).map Grid.toRows)
private def box27919_1_gram74_left : Option (Grid 12) := box27919_1_gram74_leftRows.map Grid.ofRows
private theorem box27919_1_gram74_left_eq : splitChild? row27919Orientation.signs box27919_1_gram74_run0 0 0 3 7 (74007615705495) false = box27919_1_gram74_left := by decide +kernel

private def box27919_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram74_run0 0 0 3 7 (74007615705495) true).map Grid.toRows)
private def box27919_1_gram74_right : Option (Grid 12) := box27919_1_gram74_rightRows.map Grid.ofRows
private theorem box27919_1_gram74_right_eq : splitChild? row27919Orientation.signs box27919_1_gram74_run0 0 0 3 7 (74007615705495) true = box27919_1_gram74_right := by decide +kernel

private def box27919_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram74_left.bind (run row27919Orientation.signs 20 0xa953a352a5323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_1_gram75_run0 : Option (Grid 12) := box27919_1_gram75_run0Rows.map Grid.ofRows
private theorem box27919_1_gram75_run0_eq : (box27919_1_gram74_left.bind (run row27919Orientation.signs 20 0xa953a352a5323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_1_gram75_run0 := by decide +kernel

private theorem box27919_1_gram75_run : box27919_1_gram74_left.bind (run row27919Orientation.signs 20 0xa953a352a5323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_1_gram75_run0 :=
  box27919_1_gram75_run0_eq

def box27919_1_gram75 : Tree 12 := .close 20 0xa953a352a5323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_1_gram75_checked : box27919_1_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram75_run (by decide +kernel)

private def box27919_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram74_right.bind (run row27919Orientation.signs 26 0xa593a543a3523271213032a5a395a574a593a352a791a574a174a791a19452739173945353413270978398739753437132717031))).map Grid.toRows)
private def box27919_1_gram76_run0 : Option (Grid 12) := box27919_1_gram76_run0Rows.map Grid.ofRows
private theorem box27919_1_gram76_run0_eq : (box27919_1_gram74_right.bind (run row27919Orientation.signs 26 0xa593a543a3523271213032a5a395a574a593a352a791a574a174a791a19452739173945353413270978398739753437132717031)) = box27919_1_gram76_run0 := by decide +kernel

private theorem box27919_1_gram76_run : box27919_1_gram74_right.bind (run row27919Orientation.signs 26 0xa593a543a3523271213032a5a395a574a593a352a791a574a174a791a19452739173945353413270978398739753437132717031) = box27919_1_gram76_run0 :=
  box27919_1_gram76_run0_eq

def box27919_1_gram76 : Tree 12 := .close 26 0xa593a543a3523271213032a5a395a574a593a352a791a574a174a791a19452739173945353413270978398739753437132717031
private theorem box27919_1_gram76_checked : box27919_1_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram76_run (by decide +kernel)

def box27919_1_gram74 : Tree 12 := .split 7 0x9840534140318073547143717031 3 7 (74007615705495) box27919_1_gram75 box27919_1_gram76
private theorem box27919_1_gram74_checked : box27919_1_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram73_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram74_run box27919_1_gram74_left_eq box27919_1_gram74_right_eq box27919_1_gram75_checked box27919_1_gram76_checked

private def box27919_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram73_right.bind (run row27919Orientation.signs 7 0x9871917381739753547153717031))).map Grid.toRows)
private def box27919_1_gram77_run0 : Option (Grid 12) := box27919_1_gram77_run0Rows.map Grid.ofRows
private theorem box27919_1_gram77_run0_eq : (box27919_1_gram73_right.bind (run row27919Orientation.signs 7 0x9871917381739753547153717031)) = box27919_1_gram77_run0 := by decide +kernel

private theorem box27919_1_gram77_run : box27919_1_gram73_right.bind (run row27919Orientation.signs 7 0x9871917381739753547153717031) = box27919_1_gram77_run0 :=
  box27919_1_gram77_run0_eq

private def box27919_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram77_run0 0 0 3 7 (74007615705495) false).map Grid.toRows)
private def box27919_1_gram77_left : Option (Grid 12) := box27919_1_gram77_leftRows.map Grid.ofRows
private theorem box27919_1_gram77_left_eq : splitChild? row27919Orientation.signs box27919_1_gram77_run0 0 0 3 7 (74007615705495) false = box27919_1_gram77_left := by decide +kernel

private def box27919_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram77_run0 0 0 3 7 (74007615705495) true).map Grid.toRows)
private def box27919_1_gram77_right : Option (Grid 12) := box27919_1_gram77_rightRows.map Grid.ofRows
private theorem box27919_1_gram77_right_eq : splitChild? row27919Orientation.signs box27919_1_gram77_run0 0 0 3 7 (74007615705495) true = box27919_1_gram77_right := by decide +kernel

private def box27919_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram77_left.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270))).map Grid.toRows)
private def box27919_1_gram78_run0 : Option (Grid 12) := box27919_1_gram78_run0Rows.map Grid.ofRows
private theorem box27919_1_gram78_run0_eq : (box27919_1_gram77_left.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270)) = box27919_1_gram78_run0 := by decide +kernel

private theorem box27919_1_gram78_run : box27919_1_gram77_left.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270) = box27919_1_gram78_run0 :=
  box27919_1_gram78_run0_eq

private def box27919_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram78_run0 0 0 1 7 (-68074927557911) false).map Grid.toRows)
private def box27919_1_gram78_left : Option (Grid 12) := box27919_1_gram78_leftRows.map Grid.ofRows
private theorem box27919_1_gram78_left_eq : splitChild? row27919Orientation.signs box27919_1_gram78_run0 0 0 1 7 (-68074927557911) false = box27919_1_gram78_left := by decide +kernel

private def box27919_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram78_run0 0 0 1 7 (-68074927557911) true).map Grid.toRows)
private def box27919_1_gram78_right : Option (Grid 12) := box27919_1_gram78_rightRows.map Grid.ofRows
private theorem box27919_1_gram78_right_eq : splitChild? row27919Orientation.signs box27919_1_gram78_run0 0 0 1 7 (-68074927557911) true = box27919_1_gram78_right := by decide +kernel

private def box27919_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram78_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a79153413270a1949453547143717031))).map Grid.toRows)
private def box27919_1_gram79_run0 : Option (Grid 12) := box27919_1_gram79_run0Rows.map Grid.ofRows
private theorem box27919_1_gram79_run0_eq : (box27919_1_gram78_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a79153413270a1949453547143717031)) = box27919_1_gram79_run0 := by decide +kernel

private theorem box27919_1_gram79_run : box27919_1_gram78_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a79153413270a1949453547143717031) = box27919_1_gram79_run0 :=
  box27919_1_gram79_run0_eq

def box27919_1_gram79 : Tree 12 := .close 11 0x32a5a395a574a79153413270a1949453547143717031
private theorem box27919_1_gram79_checked : box27919_1_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram78_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram79_run (by decide +kernel)

private def box27919_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram78_right.bind (run row27919Orientation.signs 16 0xa174a754a793a593a19391739753a35253413270a5745273a791547143717031))).map Grid.toRows)
private def box27919_1_gram80_run0 : Option (Grid 12) := box27919_1_gram80_run0Rows.map Grid.ofRows
private theorem box27919_1_gram80_run0_eq : (box27919_1_gram78_right.bind (run row27919Orientation.signs 16 0xa174a754a793a593a19391739753a35253413270a5745273a791547143717031)) = box27919_1_gram80_run0 := by decide +kernel

private theorem box27919_1_gram80_run : box27919_1_gram78_right.bind (run row27919Orientation.signs 16 0xa174a754a793a593a19391739753a35253413270a5745273a791547143717031) = box27919_1_gram80_run0 :=
  box27919_1_gram80_run0_eq

def box27919_1_gram80 : Tree 12 := .close 16 0xa174a754a793a593a19391739753a35253413270a5745273a791547143717031
private theorem box27919_1_gram80_checked : box27919_1_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram78_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram80_run (by decide +kernel)

def box27919_1_gram78 : Tree 12 := .split 7 0xa194917397539453534143713270 1 7 (-68074927557911) box27919_1_gram79 box27919_1_gram80
private theorem box27919_1_gram78_checked : box27919_1_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram78_run box27919_1_gram78_left_eq box27919_1_gram78_right_eq box27919_1_gram79_checked box27919_1_gram80_checked

private def box27919_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram77_right.bind (run row27919Orientation.signs 9 0x403197839873827397534253537143713270))).map Grid.toRows)
private def box27919_1_gram81_run0 : Option (Grid 12) := box27919_1_gram81_run0Rows.map Grid.ofRows
private theorem box27919_1_gram81_run0_eq : (box27919_1_gram77_right.bind (run row27919Orientation.signs 9 0x403197839873827397534253537143713270)) = box27919_1_gram81_run0 := by decide +kernel

private theorem box27919_1_gram81_run : box27919_1_gram77_right.bind (run row27919Orientation.signs 9 0x403197839873827397534253537143713270) = box27919_1_gram81_run0 :=
  box27919_1_gram81_run0_eq

private def box27919_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram81_run0 0 0 1 7 (-68074927557911) false).map Grid.toRows)
private def box27919_1_gram81_left : Option (Grid 12) := box27919_1_gram81_leftRows.map Grid.ofRows
private theorem box27919_1_gram81_left_eq : splitChild? row27919Orientation.signs box27919_1_gram81_run0 0 0 1 7 (-68074927557911) false = box27919_1_gram81_left := by decide +kernel

private def box27919_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram81_run0 0 0 1 7 (-68074927557911) true).map Grid.toRows)
private def box27919_1_gram81_right : Option (Grid 12) := box27919_1_gram81_rightRows.map Grid.ofRows
private theorem box27919_1_gram81_right_eq : splitChild? row27919Orientation.signs box27919_1_gram81_run0 0 0 1 7 (-68074927557911) true = box27919_1_gram81_right := by decide +kernel

private def box27919_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram81_left.bind (run row27919Orientation.signs 26 0x52a992a6a295a574a27452739253a79153419670427032707620a194608491738073975394539053847154715371437150717031))).map Grid.toRows)
private def box27919_1_gram82_run0 : Option (Grid 12) := box27919_1_gram82_run0Rows.map Grid.ofRows
private theorem box27919_1_gram82_run0_eq : (box27919_1_gram81_left.bind (run row27919Orientation.signs 26 0x52a992a6a295a574a27452739253a79153419670427032707620a194608491738073975394539053847154715371437150717031)) = box27919_1_gram82_run0 := by decide +kernel

private theorem box27919_1_gram82_run : box27919_1_gram81_left.bind (run row27919Orientation.signs 26 0x52a992a6a295a574a27452739253a79153419670427032707620a194608491738073975394539053847154715371437150717031) = box27919_1_gram82_run0 :=
  box27919_1_gram82_run0_eq

def box27919_1_gram82 : Tree 12 := .close 26 0x52a992a6a295a574a27452739253a79153419670427032707620a194608491738073975394539053847154715371437150717031
private theorem box27919_1_gram82_checked : box27919_1_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram81_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram82_run (by decide +kernel)

private def box27919_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram81_right.bind (run row27919Orientation.signs 25 0x52a992a6a574a2749253a79142712180967032707620a1946084908352739173807397539453607284715471537143717031))).map Grid.toRows)
private def box27919_1_gram83_run0 : Option (Grid 12) := box27919_1_gram83_run0Rows.map Grid.ofRows
private theorem box27919_1_gram83_run0_eq : (box27919_1_gram81_right.bind (run row27919Orientation.signs 25 0x52a992a6a574a2749253a79142712180967032707620a1946084908352739173807397539453607284715471537143717031)) = box27919_1_gram83_run0 := by decide +kernel

private theorem box27919_1_gram83_run : box27919_1_gram81_right.bind (run row27919Orientation.signs 25 0x52a992a6a574a2749253a79142712180967032707620a1946084908352739173807397539453607284715471537143717031) = box27919_1_gram83_run0 :=
  box27919_1_gram83_run0_eq

def box27919_1_gram83 : Tree 12 := .close 25 0x52a992a6a574a2749253a79142712180967032707620a1946084908352739173807397539453607284715471537143717031
private theorem box27919_1_gram83_checked : box27919_1_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram83_run (by decide +kernel)

def box27919_1_gram81 : Tree 12 := .split 9 0x403197839873827397534253537143713270 1 7 (-68074927557911) box27919_1_gram82 box27919_1_gram83
private theorem box27919_1_gram81_checked : box27919_1_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram81_run box27919_1_gram81_left_eq box27919_1_gram81_right_eq box27919_1_gram82_checked box27919_1_gram83_checked

def box27919_1_gram77 : Tree 12 := .split 7 0x9871917381739753547153717031 3 7 (74007615705495) box27919_1_gram78 box27919_1_gram81
private theorem box27919_1_gram77_checked : box27919_1_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram73_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram77_run box27919_1_gram77_left_eq box27919_1_gram77_right_eq box27919_1_gram78_checked box27919_1_gram81_checked

def box27919_1_gram73 : Tree 12 := .split 4 0x9475437597839753 1 7 (-74007615705497) box27919_1_gram74 box27919_1_gram77
private theorem box27919_1_gram73_checked : box27919_1_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram73_run box27919_1_gram73_left_eq box27919_1_gram73_right_eq box27919_1_gram74_checked box27919_1_gram77_checked

private def box27919_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram72_right.bind (run row27919Orientation.signs 7 0x2130978398759783985397535371))).map Grid.toRows)
private def box27919_1_gram84_run0 : Option (Grid 12) := box27919_1_gram84_run0Rows.map Grid.ofRows
private theorem box27919_1_gram84_run0_eq : (box27919_1_gram72_right.bind (run row27919Orientation.signs 7 0x2130978398759783985397535371)) = box27919_1_gram84_run0 := by decide +kernel

private theorem box27919_1_gram84_run : box27919_1_gram72_right.bind (run row27919Orientation.signs 7 0x2130978398759783985397535371) = box27919_1_gram84_run0 :=
  box27919_1_gram84_run0_eq

private def box27919_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram84_run0 0 0 1 7 (-74007615705497) false).map Grid.toRows)
private def box27919_1_gram84_left : Option (Grid 12) := box27919_1_gram84_leftRows.map Grid.ofRows
private theorem box27919_1_gram84_left_eq : splitChild? row27919Orientation.signs box27919_1_gram84_run0 0 0 1 7 (-74007615705497) false = box27919_1_gram84_left := by decide +kernel

private def box27919_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram84_run0 0 0 1 7 (-74007615705497) true).map Grid.toRows)
private def box27919_1_gram84_right : Option (Grid 12) := box27919_1_gram84_rightRows.map Grid.ofRows
private theorem box27919_1_gram84_right_eq : splitChild? row27919Orientation.signs box27919_1_gram84_run0 0 0 1 7 (-74007615705497) true = box27919_1_gram84_right := by decide +kernel

private def box27919_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram84_left.bind (run row27919Orientation.signs 10 0x3210435021303210502121305471827132713210))).map Grid.toRows)
private def box27919_1_gram85_run0 : Option (Grid 12) := box27919_1_gram85_run0Rows.map Grid.ofRows
private theorem box27919_1_gram85_run0_eq : (box27919_1_gram84_left.bind (run row27919Orientation.signs 10 0x3210435021303210502121305471827132713210)) = box27919_1_gram85_run0 := by decide +kernel

private theorem box27919_1_gram85_run : box27919_1_gram84_left.bind (run row27919Orientation.signs 10 0x3210435021303210502121305471827132713210) = box27919_1_gram85_run0 :=
  box27919_1_gram85_run0_eq

private def box27919_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram85_run0 0 0 3 7 (97738368295837) false).map Grid.toRows)
private def box27919_1_gram85_left : Option (Grid 12) := box27919_1_gram85_leftRows.map Grid.ofRows
private theorem box27919_1_gram85_left_eq : splitChild? row27919Orientation.signs box27919_1_gram85_run0 0 0 3 7 (97738368295837) false = box27919_1_gram85_left := by decide +kernel

private def box27919_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram85_run0 0 0 3 7 (97738368295837) true).map Grid.toRows)
private def box27919_1_gram85_right : Option (Grid 12) := box27919_1_gram85_rightRows.map Grid.ofRows
private theorem box27919_1_gram85_right_eq : splitChild? row27919Orientation.signs box27919_1_gram85_run0 0 0 3 7 (97738368295837) true = box27919_1_gram85_right := by decide +kernel

private def box27919_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram85_left.bind (run row27919Orientation.signs 3 0x403181734371))).map Grid.toRows)
private def box27919_1_gram86_run0 : Option (Grid 12) := box27919_1_gram86_run0Rows.map Grid.ofRows
private theorem box27919_1_gram86_run0_eq : (box27919_1_gram85_left.bind (run row27919Orientation.signs 3 0x403181734371)) = box27919_1_gram86_run0 := by decide +kernel

private theorem box27919_1_gram86_run : box27919_1_gram85_left.bind (run row27919Orientation.signs 3 0x403181734371) = box27919_1_gram86_run0 :=
  box27919_1_gram86_run0_eq

private def box27919_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram86_run0 0 0 1 7 (-79940303853083) false).map Grid.toRows)
private def box27919_1_gram86_left : Option (Grid 12) := box27919_1_gram86_leftRows.map Grid.ofRows
private theorem box27919_1_gram86_left_eq : splitChild? row27919Orientation.signs box27919_1_gram86_run0 0 0 1 7 (-79940303853083) false = box27919_1_gram86_left := by decide +kernel

private def box27919_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram86_run0 0 0 1 7 (-79940303853083) true).map Grid.toRows)
private def box27919_1_gram86_right : Option (Grid 12) := box27919_1_gram86_rightRows.map Grid.ofRows
private theorem box27919_1_gram86_right_eq : splitChild? row27919Orientation.signs box27919_1_gram86_run0 0 0 1 7 (-79940303853083) true = box27919_1_gram86_right := by decide +kernel

private def box27919_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram86_left.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031))).map Grid.toRows)
private def box27919_1_gram87_run0 : Option (Grid 12) := box27919_1_gram87_run0Rows.map Grid.ofRows
private theorem box27919_1_gram87_run0_eq : (box27919_1_gram86_left.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031)) = box27919_1_gram87_run0 := by decide +kernel

private theorem box27919_1_gram87_run : box27919_1_gram86_left.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031) = box27919_1_gram87_run0 :=
  box27919_1_gram87_run0_eq

def box27919_1_gram87 : Tree 12 := .close 11 0x20866082806282712180608481738073847182717031
private theorem box27919_1_gram87_checked : box27919_1_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram86_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram87_run (by decide +kernel)

private def box27919_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram86_right.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031))).map Grid.toRows)
private def box27919_1_gram88_run0 : Option (Grid 12) := box27919_1_gram88_run0Rows.map Grid.ofRows
private theorem box27919_1_gram88_run0_eq : (box27919_1_gram86_right.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031)) = box27919_1_gram88_run0 := by decide +kernel

private theorem box27919_1_gram88_run : box27919_1_gram86_right.bind (run row27919Orientation.signs 11 0x20866082806282712180608481738073847182717031) = box27919_1_gram88_run0 :=
  box27919_1_gram88_run0_eq

def box27919_1_gram88 : Tree 12 := .close 11 0x20866082806282712180608481738073847182717031
private theorem box27919_1_gram88_checked : box27919_1_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram88_run (by decide +kernel)

def box27919_1_gram86 : Tree 12 := .split 3 0x403181734371 1 7 (-79940303853083) box27919_1_gram87 box27919_1_gram88
private theorem box27919_1_gram86_checked : box27919_1_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram86_run box27919_1_gram86_left_eq box27919_1_gram86_right_eq box27919_1_gram87_checked box27919_1_gram88_checked

private def box27919_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram85_right.bind (run row27919Orientation.signs 27 0x21b6b175618461826152b781b281648021303210b175b753658240812130b397b785978398738573827381738073b753537132717031))).map Grid.toRows)
private def box27919_1_gram89_run0 : Option (Grid 12) := box27919_1_gram89_run0Rows.map Grid.ofRows
private theorem box27919_1_gram89_run0_eq : (box27919_1_gram85_right.bind (run row27919Orientation.signs 27 0x21b6b175618461826152b781b281648021303210b175b753658240812130b397b785978398738573827381738073b753537132717031)) = box27919_1_gram89_run0 := by decide +kernel

private theorem box27919_1_gram89_run : box27919_1_gram85_right.bind (run row27919Orientation.signs 27 0x21b6b175618461826152b781b281648021303210b175b753658240812130b397b785978398738573827381738073b753537132717031) = box27919_1_gram89_run0 :=
  box27919_1_gram89_run0_eq

def box27919_1_gram89 : Tree 12 := .close 27 0x21b6b175618461826152b781b281648021303210b175b753658240812130b397b785978398738573827381738073b753537132717031
private theorem box27919_1_gram89_checked : box27919_1_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram89_run (by decide +kernel)

def box27919_1_gram85 : Tree 12 := .split 10 0x3210435021303210502121305471827132713210 3 7 (97738368295837) box27919_1_gram86 box27919_1_gram89
private theorem box27919_1_gram85_checked : box27919_1_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram85_run box27919_1_gram85_left_eq box27919_1_gram85_right_eq box27919_1_gram86_checked box27919_1_gram89_checked

private def box27919_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram84_right.bind (run row27919Orientation.signs 5 0x82714375547153717031))).map Grid.toRows)
private def box27919_1_gram90_run0 : Option (Grid 12) := box27919_1_gram90_run0Rows.map Grid.ofRows
private theorem box27919_1_gram90_run0_eq : (box27919_1_gram84_right.bind (run row27919Orientation.signs 5 0x82714375547153717031)) = box27919_1_gram90_run0 := by decide +kernel

private theorem box27919_1_gram90_run : box27919_1_gram84_right.bind (run row27919Orientation.signs 5 0x82714375547153717031) = box27919_1_gram90_run0 :=
  box27919_1_gram90_run0_eq

private def box27919_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram90_run0 0 0 3 7 (97738368295837) false).map Grid.toRows)
private def box27919_1_gram90_left : Option (Grid 12) := box27919_1_gram90_leftRows.map Grid.ofRows
private theorem box27919_1_gram90_left_eq : splitChild? row27919Orientation.signs box27919_1_gram90_run0 0 0 3 7 (97738368295837) false = box27919_1_gram90_left := by decide +kernel

private def box27919_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram90_run0 0 0 3 7 (97738368295837) true).map Grid.toRows)
private def box27919_1_gram90_right : Option (Grid 12) := box27919_1_gram90_rightRows.map Grid.ofRows
private theorem box27919_1_gram90_right_eq : splitChild? row27919Orientation.signs box27919_1_gram90_run0 0 0 3 7 (97738368295837) true = box27919_1_gram90_right := by decide +kernel

private def box27919_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram90_left.bind (run row27919Orientation.signs 32 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a1866182637280628271218061b5b1756184765365826372806282712180b7859475608491738471827140314280218032709783987385738273817380739753925360725371437170313270))).map Grid.toRows)
private def box27919_1_gram91_run0 : Option (Grid 12) := box27919_1_gram91_run0Rows.map Grid.ofRows
private theorem box27919_1_gram91_run0_eq : (box27919_1_gram90_left.bind (run row27919Orientation.signs 32 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a1866182637280628271218061b5b1756184765365826372806282712180b7859475608491738471827140314280218032709783987385738273817380739753925360725371437170313270)) = box27919_1_gram91_run0 := by decide +kernel

private def box27919_1_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram91_run0.bind (run row27919Orientation.signs 26 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a18661826372806282712180))).map Grid.toRows)
private def box27919_1_gram91_run32 : Option (Grid 12) := box27919_1_gram91_run32Rows.map Grid.ofRows
private theorem box27919_1_gram91_run32_eq : (box27919_1_gram91_run0.bind (run row27919Orientation.signs 26 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a18661826372806282712180)) = box27919_1_gram91_run32 := by decide +kernel

private theorem box27919_1_gram91_run : box27919_1_gram90_left.bind (run row27919Orientation.signs 58 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a1866182637280628271218061b5b1756184765365826372806282712180b7859475608491738471827140314280218032709783987385738273817380739753925360725371437170313270) = box27919_1_gram91_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a1866182637280628271218061b5b1756184765365826372806282712180b7859475608491738471827140314280218032709783987385738273817380739753925360725371437170313270 box27919_1_gram91_run0_eq (box27919_1_gram91_run32_eq)

def box27919_1_gram91 : Tree 12 := .close 58 0x972092a696a4a27496839083708364826382637280627632a7916481608163718271427164802180a1866182637280628271218061b5b1756184765365826372806282712180b7859475608491738471827140314280218032709783987385738273817380739753925360725371437170313270
private theorem box27919_1_gram91_checked : box27919_1_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram91_run (by decide +kernel)

private def box27919_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram90_right.bind (run row27919Orientation.signs 17 0x20866082806282712180608484718271403121808273817380734371327170313210))).map Grid.toRows)
private def box27919_1_gram92_run0 : Option (Grid 12) := box27919_1_gram92_run0Rows.map Grid.ofRows
private theorem box27919_1_gram92_run0_eq : (box27919_1_gram90_right.bind (run row27919Orientation.signs 17 0x20866082806282712180608484718271403121808273817380734371327170313210)) = box27919_1_gram92_run0 := by decide +kernel

private theorem box27919_1_gram92_run : box27919_1_gram90_right.bind (run row27919Orientation.signs 17 0x20866082806282712180608484718271403121808273817380734371327170313210) = box27919_1_gram92_run0 :=
  box27919_1_gram92_run0_eq

def box27919_1_gram92 : Tree 12 := .close 17 0x20866082806282712180608484718271403121808273817380734371327170313210
private theorem box27919_1_gram92_checked : box27919_1_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram92_run (by decide +kernel)

def box27919_1_gram90 : Tree 12 := .split 5 0x82714375547153717031 3 7 (97738368295837) box27919_1_gram91 box27919_1_gram92
private theorem box27919_1_gram90_checked : box27919_1_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram90_run box27919_1_gram90_left_eq box27919_1_gram90_right_eq box27919_1_gram91_checked box27919_1_gram92_checked

def box27919_1_gram84 : Tree 12 := .split 7 0x2130978398759783985397535371 1 7 (-74007615705497) box27919_1_gram85 box27919_1_gram90
private theorem box27919_1_gram84_checked : box27919_1_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram84_run box27919_1_gram84_left_eq box27919_1_gram84_right_eq box27919_1_gram85_checked box27919_1_gram90_checked

def box27919_1_gram72 : Tree 12 := .split 2 0x85415471 3 7 (85872992000666) box27919_1_gram73 box27919_1_gram84
private theorem box27919_1_gram72_checked : box27919_1_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram72_run box27919_1_gram72_left_eq box27919_1_gram72_right_eq box27919_1_gram73_checked box27919_1_gram84_checked

def box27919_1_gram58 : Tree 12 := .split 0 0x0 1 7 (-85872992000668) box27919_1_gram59 box27919_1_gram72
theorem box27919_1_gram58_checked : box27919_1_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram58_run box27919_1_gram58_left_eq box27919_1_gram58_right_eq box27919_1_gram59_checked box27919_1_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
