module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram213_right.bind (run row21995Orientation.signs 3 0xa1b991b0b051))).map Grid.toRows)
private def box21995_11_gram231_run0 : Option (Grid 12) := box21995_11_gram231_run0Rows.map Grid.ofRows
private theorem box21995_11_gram231_run0_eq : (box21995_11_gram213_right.bind (run row21995Orientation.signs 3 0xa1b991b0b051)) = box21995_11_gram231_run0 := by decide +kernel

private theorem box21995_11_gram231_run : box21995_11_gram213_right.bind (run row21995Orientation.signs 3 0xa1b991b0b051) = box21995_11_gram231_run0 :=
  box21995_11_gram231_run0_eq

private def box21995_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram231_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram231_left : Option (Grid 12) := box21995_11_gram231_leftRows.map Grid.ofRows
private theorem box21995_11_gram231_left_eq : splitChild? row21995Orientation.signs box21995_11_gram231_run0 0 0 0 5 (175995856655868) false = box21995_11_gram231_left := by decide +kernel

private def box21995_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram231_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram231_right : Option (Grid 12) := box21995_11_gram231_rightRows.map Grid.ofRows
private theorem box21995_11_gram231_right_eq : splitChild? row21995Orientation.signs box21995_11_gram231_run0 0 0 0 5 (175995856655868) true = box21995_11_gram231_right := by decide +kernel

private def box21995_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram231_left.bind (run row21995Orientation.signs 32 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b6902130738560b27532321073857532b251b69021303210738560b275322130321073857532a091b25191b0b690213032107385a0b290b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram232_run0 : Option (Grid 12) := box21995_11_gram232_run0Rows.map Grid.ofRows
private theorem box21995_11_gram232_run0_eq : (box21995_11_gram231_left.bind (run row21995Orientation.signs 32 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b6902130738560b27532321073857532b251b69021303210738560b275322130321073857532a091b25191b0b690213032107385a0b290b1b351b251b05121505310)) = box21995_11_gram232_run0 := by decide +kernel

private def box21995_11_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram232_run0.bind (run row21995Orientation.signs 28 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b690))).map Grid.toRows)
private def box21995_11_gram232_run32 : Option (Grid 12) := box21995_11_gram232_run32Rows.map Grid.ofRows
private theorem box21995_11_gram232_run32_eq : (box21995_11_gram232_run0.bind (run row21995Orientation.signs 28 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b690)) = box21995_11_gram232_run32 := by decide +kernel

private theorem box21995_11_gram232_run : box21995_11_gram231_left.bind (run row21995Orientation.signs 60 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b6902130738560b27532321073857532b251b69021303210738560b275322130321073857532a091b25191b0b690213032107385a0b290b1b351b251b05121505310) = box21995_11_gram232_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b6902130738560b27532321073857532b251b69021303210738560b275322130321073857532a091b25191b0b690213032107385a0b290b1b351b251b05121505310 box21995_11_gram232_run0_eq (box21995_11_gram232_run32_eq)

private def box21995_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram232_run32 0 0 1 11 (131844377245246) false).map Grid.toRows)
private def box21995_11_gram232_left : Option (Grid 12) := box21995_11_gram232_leftRows.map Grid.ofRows
private theorem box21995_11_gram232_left_eq : splitChild? row21995Orientation.signs box21995_11_gram232_run32 0 0 1 11 (131844377245246) false = box21995_11_gram232_left := by decide +kernel

private def box21995_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram232_run32 0 0 1 11 (131844377245246) true).map Grid.toRows)
private def box21995_11_gram232_right : Option (Grid 12) := box21995_11_gram232_rightRows.map Grid.ofRows
private theorem box21995_11_gram232_right_eq : splitChild? row21995Orientation.signs box21995_11_gram232_run32 0 0 1 11 (131844377245246) true = box21995_11_gram232_right := by decide +kernel

private def box21995_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram232_left.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b2978194719741a6b0b690b4609460921074baa0977194a06498b360b2b73297819741b321a6b091b0b690b4609460b31074ba60b2b73290b1b351b251b051b321b460))).map Grid.toRows)
private def box21995_11_gram233_run0 : Option (Grid 12) := box21995_11_gram233_run0Rows.map Grid.ofRows
private theorem box21995_11_gram233_run0_eq : (box21995_11_gram232_left.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b2978194719741a6b0b690b4609460921074baa0977194a06498b360b2b73297819741b321a6b091b0b690b4609460b31074ba60b2b73290b1b351b251b051b321b460)) = box21995_11_gram233_run0 := by decide +kernel

private def box21995_11_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram233_run0.bind (run row21995Orientation.signs 19 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b29781))).map Grid.toRows)
private def box21995_11_gram233_run32 : Option (Grid 12) := box21995_11_gram233_run32Rows.map Grid.ofRows
private theorem box21995_11_gram233_run32_eq : (box21995_11_gram233_run0.bind (run row21995Orientation.signs 19 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b29781)) = box21995_11_gram233_run32 := by decide +kernel

private theorem box21995_11_gram233_run : box21995_11_gram232_left.bind (run row21995Orientation.signs 51 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b2978194719741a6b0b690b4609460921074baa0977194a06498b360b2b73297819741b321a6b091b0b690b4609460b31074ba60b2b73290b1b351b251b051b321b460) = box21995_11_gram233_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b2978194719741a6b0b690b4609460921074baa0977194a06498b360b2b73297819741b321a6b091b0b690b4609460b31074ba60b2b73290b1b351b251b051b321b460 box21995_11_gram233_run0_eq (box21995_11_gram233_run32_eq)

def box21995_11_gram233 : Tree 12 := .close 51 0x3120219661a4a174a164749197819741a6b0b690946074baa197a0977194a06461b260b2978194719741a6b0b690b4609460921074baa0977194a06498b360b2b73297819741b321a6b091b0b690b4609460b31074ba60b2b73290b1b351b251b051b321b460
private theorem box21995_11_gram233_checked : box21995_11_gram233.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram232_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram233_run (by decide +kernel)

private def box21995_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram232_right.bind (run row21995Orientation.signs 32 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074baa0977194a094a064b25360b24091978194719741a6b091b0b690b46094608130b31074baa097a064809360b2b73290b19781b351b251b051b321a6b091b0b460))).map Grid.toRows)
private def box21995_11_gram234_run0 : Option (Grid 12) := box21995_11_gram234_run0Rows.map Grid.ofRows
private theorem box21995_11_gram234_run0_eq : (box21995_11_gram232_right.bind (run row21995Orientation.signs 32 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074baa0977194a094a064b25360b24091978194719741a6b091b0b690b46094608130b31074baa097a064809360b2b73290b19781b351b251b051b321a6b091b0b460)) = box21995_11_gram234_run0 := by decide +kernel

private def box21995_11_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram234_run0.bind (run row21995Orientation.signs 16 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074ba))).map Grid.toRows)
private def box21995_11_gram234_run32 : Option (Grid 12) := box21995_11_gram234_run32Rows.map Grid.ofRows
private theorem box21995_11_gram234_run32_eq : (box21995_11_gram234_run0.bind (run row21995Orientation.signs 16 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074ba)) = box21995_11_gram234_run32 := by decide +kernel

private theorem box21995_11_gram234_run : box21995_11_gram232_right.bind (run row21995Orientation.signs 48 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074baa0977194a094a064b25360b24091978194719741a6b091b0b690b46094608130b31074baa097a064809360b2b73290b19781b351b251b051b321a6b091b0b460) = box21995_11_gram234_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074baa0977194a094a064b25360b24091978194719741a6b091b0b690b46094608130b31074baa097a064809360b2b73290b19781b351b251b051b321a6b091b0b460 box21995_11_gram234_run0_eq (box21995_11_gram234_run32_eq)

def box21995_11_gram234 : Tree 12 := .close 48 0x76a47462764242b17691749197819741a6b061b0b4a0b6906190b460946074baa0977194a094a064b25360b24091978194719741a6b091b0b690b46094608130b31074baa097a064809360b2b73290b19781b351b251b051b321a6b091b0b460
private theorem box21995_11_gram234_checked : box21995_11_gram234.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram234_run (by decide +kernel)

def box21995_11_gram232 : Tree 12 := .split 60 0x97b8a097a064b732a6b0b69097b8a097738560b2b732753271329781b6907120321097b8738598b3705360b2b73275327132b251b321b6902130738560b27532321073857532b251b69021303210738560b275322130321073857532a091b25191b0b690213032107385a0b290b1b351b251b05121505310 1 11 (131844377245246) box21995_11_gram233 box21995_11_gram234
private theorem box21995_11_gram232_checked : box21995_11_gram232.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram231_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram232_run box21995_11_gram232_left_eq box21995_11_gram232_right_eq box21995_11_gram233_checked box21995_11_gram234_checked

private def box21995_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram231_right.bind (run row21995Orientation.signs 6 0x7385a0b2b251325021505310))).map Grid.toRows)
private def box21995_11_gram235_run0 : Option (Grid 12) := box21995_11_gram235_run0Rows.map Grid.ofRows
private theorem box21995_11_gram235_run0_eq : (box21995_11_gram231_right.bind (run row21995Orientation.signs 6 0x7385a0b2b251325021505310)) = box21995_11_gram235_run0 := by decide +kernel

private theorem box21995_11_gram235_run : box21995_11_gram231_right.bind (run row21995Orientation.signs 6 0x7385a0b2b251325021505310) = box21995_11_gram235_run0 :=
  box21995_11_gram235_run0_eq

private def box21995_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram235_run0 0 0 1 11 (131844377245246) false).map Grid.toRows)
private def box21995_11_gram235_left : Option (Grid 12) := box21995_11_gram235_leftRows.map Grid.ofRows
private theorem box21995_11_gram235_left_eq : splitChild? row21995Orientation.signs box21995_11_gram235_run0 0 0 1 11 (131844377245246) false = box21995_11_gram235_left := by decide +kernel

private def box21995_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram235_run0 0 0 1 11 (131844377245246) true).map Grid.toRows)
private def box21995_11_gram235_right : Option (Grid 12) := box21995_11_gram235_rightRows.map Grid.ofRows
private theorem box21995_11_gram235_right_eq : splitChild? row21995Orientation.signs box21995_11_gram235_run0 0 0 1 11 (131844377245246) true = box21995_11_gram235_right := by decide +kernel

private def box21995_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram235_left.bind (run row21995Orientation.signs 12 0xb69060b2b690b25360b2b690b310b25390b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram236_run0 : Option (Grid 12) := box21995_11_gram236_run0Rows.map Grid.ofRows
private theorem box21995_11_gram236_run0_eq : (box21995_11_gram235_left.bind (run row21995Orientation.signs 12 0xb69060b2b690b25360b2b690b310b25390b1b351b251b051)) = box21995_11_gram236_run0 := by decide +kernel

private theorem box21995_11_gram236_run : box21995_11_gram235_left.bind (run row21995Orientation.signs 12 0xb69060b2b690b25360b2b690b310b25390b1b351b251b051) = box21995_11_gram236_run0 :=
  box21995_11_gram236_run0_eq

private def box21995_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram236_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram236_left : Option (Grid 12) := box21995_11_gram236_leftRows.map Grid.ofRows
private theorem box21995_11_gram236_left_eq : splitChild? row21995Orientation.signs box21995_11_gram236_run0 0 0 0 5 (181366732883508) false = box21995_11_gram236_left := by decide +kernel

private def box21995_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram236_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram236_right : Option (Grid 12) := box21995_11_gram236_rightRows.map Grid.ofRows
private theorem box21995_11_gram236_right_eq : splitChild? row21995Orientation.signs box21995_11_gram236_run0 0 0 0 5 (181366732883508) true = box21995_11_gram236_right := by decide +kernel

private def box21995_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram236_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460946074ba97b8a097738560b27052b73275327132703291b0b690b460b7207120321097b8738598b3b25360b2b7327032a0b190b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram237_run0 : Option (Grid 12) := box21995_11_gram237_run0Rows.map Grid.ofRows
private theorem box21995_11_gram237_run0_eq : (box21995_11_gram236_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460946074ba97b8a097738560b27052b73275327132703291b0b690b460b7207120321097b8738598b3b25360b2b7327032a0b190b1b351b251b051325021505310)) = box21995_11_gram237_run0 := by decide +kernel

private def box21995_11_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram237_run0.bind (run row21995Orientation.signs 16 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460))).map Grid.toRows)
private def box21995_11_gram237_run32 : Option (Grid 12) := box21995_11_gram237_run32Rows.map Grid.ofRows
private theorem box21995_11_gram237_run32_eq : (box21995_11_gram237_run0.bind (run row21995Orientation.signs 16 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460)) = box21995_11_gram237_run32 := by decide +kernel

private theorem box21995_11_gram237_run : box21995_11_gram236_left.bind (run row21995Orientation.signs 48 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460946074ba97b8a097738560b27052b73275327132703291b0b690b460b7207120321097b8738598b3b25360b2b7327032a0b190b1b351b251b051325021505310) = box21995_11_gram237_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460946074ba97b8a097738560b27052b73275327132703291b0b690b460b7207120321097b8738598b3b25360b2b7327032a0b190b1b351b251b051325021505310 box21995_11_gram237_run0_eq (box21995_11_gram237_run32_eq)

def box21995_11_gram237 : Tree 12 := .close 48 0x9741946074ba71ba97b8b7a4a194a16461b2b732749140919471a6b0b690b460946074ba97b8a097738560b27052b73275327132703291b0b690b460b7207120321097b8738598b3b25360b2b7327032a0b190b1b351b251b051325021505310
private theorem box21995_11_gram237_checked : box21995_11_gram237.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram236_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram237_run (by decide +kernel)

private def box21995_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram236_right.bind (run row21995Orientation.signs 32 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097738560b27052b7327532a091409191b0b690b4609460b7207120321097b8738598b39083b2538053705360b2b732753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram238_run0 : Option (Grid 12) := box21995_11_gram238_run0Rows.map Grid.ofRows
private theorem box21995_11_gram238_run0_eq : (box21995_11_gram236_right.bind (run row21995Orientation.signs 32 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097738560b27052b7327532a091409191b0b690b4609460b7207120321097b8738598b39083b2538053705360b2b732753271327032b351b251b051325021505310)) = box21995_11_gram238_run0 := by decide +kernel

private def box21995_11_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram238_run0.bind (run row21995Orientation.signs 31 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097))).map Grid.toRows)
private def box21995_11_gram238_run32 : Option (Grid 12) := box21995_11_gram238_run32Rows.map Grid.ofRows
private theorem box21995_11_gram238_run32_eq : (box21995_11_gram238_run0.bind (run row21995Orientation.signs 31 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097)) = box21995_11_gram238_run32 := by decide +kernel

private theorem box21995_11_gram238_run : box21995_11_gram236_right.bind (run row21995Orientation.signs 63 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097738560b27052b7327532a091409191b0b690b4609460b7207120321097b8738598b39083b2538053705360b2b732753271327032b351b251b051325021505310) = box21995_11_gram238_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097738560b27052b7327532a091409191b0b690b4609460b7207120321097b8738598b39083b2538053705360b2b732753271327032b351b251b051325021505310 box21995_11_gram238_run0_eq (box21995_11_gram238_run32_eq)

def box21995_11_gram238 : Tree 12 := .close 63 0xb175b7a4b1a471a4a194a1747491978194719741b4a0b460946074baa197a0977194a16461b260b2b732409194719741a6b0b690b460946074ba97b8a097738560b27052b7327532a091409191b0b690b4609460b7207120321097b8738598b39083b2538053705360b2b732753271327032b351b251b051325021505310
private theorem box21995_11_gram238_checked : box21995_11_gram238.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram236_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram238_run (by decide +kernel)

def box21995_11_gram236 : Tree 12 := .split 12 0xb69060b2b690b25360b2b690b310b25390b1b351b251b051 0 5 (181366732883508) box21995_11_gram237 box21995_11_gram238
private theorem box21995_11_gram236_checked : box21995_11_gram236.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram235_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram236_run box21995_11_gram236_left_eq box21995_11_gram236_right_eq box21995_11_gram237_checked box21995_11_gram238_checked

private def box21995_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram235_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b2b69097b860b2b732a1b998b3b253a091b690b31090b1b051))).map Grid.toRows)
private def box21995_11_gram239_run0 : Option (Grid 12) := box21995_11_gram239_run0Rows.map Grid.ofRows
private theorem box21995_11_gram239_run0_eq : (box21995_11_gram235_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b2b69097b860b2b732a1b998b3b253a091b690b31090b1b051)) = box21995_11_gram239_run0 := by decide +kernel

private theorem box21995_11_gram239_run : box21995_11_gram235_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b2b69097b860b2b732a1b998b3b253a091b690b31090b1b051) = box21995_11_gram239_run0 :=
  box21995_11_gram239_run0_eq

private def box21995_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram239_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram239_left : Option (Grid 12) := box21995_11_gram239_leftRows.map Grid.ofRows
private theorem box21995_11_gram239_left_eq : splitChild? row21995Orientation.signs box21995_11_gram239_run0 0 0 0 5 (181366732883508) false = box21995_11_gram239_left := by decide +kernel

private def box21995_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram239_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram239_right : Option (Grid 12) := box21995_11_gram239_rightRows.map Grid.ofRows
private theorem box21995_11_gram239_right_eq : splitChild? row21995Orientation.signs box21995_11_gram239_run0 0 0 0 5 (181366732883508) true = box21995_11_gram239_right := by decide +kernel

private def box21995_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram239_left.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719460b2b73274914091978191b0b690b46094607120321074ba738598b3b25360b2b73271327032b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_11_gram240_run0 : Option (Grid 12) := box21995_11_gram240_run0Rows.map Grid.ofRows
private theorem box21995_11_gram240_run0_eq : (box21995_11_gram239_left.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719460b2b73274914091978191b0b690b46094607120321074ba738598b3b25360b2b73271327032b351b251b051b460325021505310)) = box21995_11_gram240_run0 := by decide +kernel

private theorem box21995_11_gram240_run : box21995_11_gram239_left.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a4719460b2b73274914091978191b0b690b46094607120321074ba738598b3b25360b2b73271327032b351b251b051b460325021505310) = box21995_11_gram240_run0 :=
  box21995_11_gram240_run0_eq

def box21995_11_gram240 : Tree 12 := .close 32 0x9741946074ba97b8b7a4719460b2b73274914091978191b0b690b46094607120321074ba738598b3b25360b2b73271327032b351b251b051b460325021505310
private theorem box21995_11_gram240_checked : box21995_11_gram240.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram239_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram240_run (by decide +kernel)

private def box21995_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram239_right.bind (run row21995Orientation.signs 32 0xa764764242b174919781a6b0b4a0b690b460946074baa0977194a094a06460b2b732409197819741a6b091b0b690b46094607120321074baa0979083b253805360b2b73271327032a0b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_11_gram241_run0 : Option (Grid 12) := box21995_11_gram241_run0Rows.map Grid.ofRows
private theorem box21995_11_gram241_run0_eq : (box21995_11_gram239_right.bind (run row21995Orientation.signs 32 0xa764764242b174919781a6b0b4a0b690b460946074baa0977194a094a06460b2b732409197819741a6b091b0b690b46094607120321074baa0979083b253805360b2b73271327032a0b1b351b251b051b460325021505310)) = box21995_11_gram241_run0 := by decide +kernel

private def box21995_11_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram241_run0.bind (run row21995Orientation.signs 12 0xa764764242b174919781a6b0b4a0b690b460946074baa097))).map Grid.toRows)
private def box21995_11_gram241_run32 : Option (Grid 12) := box21995_11_gram241_run32Rows.map Grid.ofRows
private theorem box21995_11_gram241_run32_eq : (box21995_11_gram241_run0.bind (run row21995Orientation.signs 12 0xa764764242b174919781a6b0b4a0b690b460946074baa097)) = box21995_11_gram241_run32 := by decide +kernel

private theorem box21995_11_gram241_run : box21995_11_gram239_right.bind (run row21995Orientation.signs 44 0xa764764242b174919781a6b0b4a0b690b460946074baa0977194a094a06460b2b732409197819741a6b091b0b690b46094607120321074baa0979083b253805360b2b73271327032a0b1b351b251b051b460325021505310) = box21995_11_gram241_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa764764242b174919781a6b0b4a0b690b460946074baa0977194a094a06460b2b732409197819741a6b091b0b690b46094607120321074baa0979083b253805360b2b73271327032a0b1b351b251b051b460325021505310 box21995_11_gram241_run0_eq (box21995_11_gram241_run32_eq)

def box21995_11_gram241 : Tree 12 := .close 44 0xa764764242b174919781a6b0b4a0b690b460946074baa0977194a094a06460b2b732409197819741a6b091b0b690b46094607120321074baa0979083b253805360b2b73271327032a0b1b351b251b051b460325021505310
private theorem box21995_11_gram241_checked : box21995_11_gram241.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram239_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram241_run (by decide +kernel)

def box21995_11_gram239 : Tree 12 := .split 16 0xb69060b2b69060b2b69097b860b2b732a1b998b3b253a091b690b31090b1b051 0 5 (181366732883508) box21995_11_gram240 box21995_11_gram241
private theorem box21995_11_gram239_checked : box21995_11_gram239.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram235_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram239_run box21995_11_gram239_left_eq box21995_11_gram239_right_eq box21995_11_gram240_checked box21995_11_gram241_checked

def box21995_11_gram235 : Tree 12 := .split 6 0x7385a0b2b251325021505310 1 11 (131844377245246) box21995_11_gram236 box21995_11_gram239
private theorem box21995_11_gram235_checked : box21995_11_gram235.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram231_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram235_run box21995_11_gram235_left_eq box21995_11_gram235_right_eq box21995_11_gram236_checked box21995_11_gram239_checked

def box21995_11_gram231 : Tree 12 := .split 3 0xa1b991b0b051 0 5 (175995856655868) box21995_11_gram232 box21995_11_gram235
theorem box21995_11_gram231_checked : box21995_11_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram213_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram231_run box21995_11_gram231_left_eq box21995_11_gram231_right_eq box21995_11_gram232_checked box21995_11_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
