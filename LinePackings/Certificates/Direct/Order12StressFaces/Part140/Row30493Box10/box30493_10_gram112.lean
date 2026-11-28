module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram96_right.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
private def box30493_10_gram112_run0 : Option (Grid 12) := box30493_10_gram112_run0Rows.map Grid.ofRows
private theorem box30493_10_gram112_run0_eq : (box30493_10_gram96_right.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_10_gram112_run0 := by decide +kernel

private theorem box30493_10_gram112_run : box30493_10_gram96_right.bind (run row30493Orientation.signs 2 0x87208253) = box30493_10_gram112_run0 :=
  box30493_10_gram112_run0_eq

private def box30493_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram112_run0 0 0 2 3 (92925723793107) false).map Grid.toRows)
private def box30493_10_gram112_left : Option (Grid 12) := box30493_10_gram112_leftRows.map Grid.ofRows
private theorem box30493_10_gram112_left_eq : splitChild? row30493Orientation.signs box30493_10_gram112_run0 0 0 2 3 (92925723793107) false = box30493_10_gram112_left := by decide +kernel

private def box30493_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram112_run0 0 0 2 3 (92925723793107) true).map Grid.toRows)
private def box30493_10_gram112_right : Option (Grid 12) := box30493_10_gram112_rightRows.map Grid.ofRows
private theorem box30493_10_gram112_right_eq : splitChild? row30493Orientation.signs box30493_10_gram112_run0 0 0 2 3 (92925723793107) true = box30493_10_gram112_right := by decide +kernel

private def box30493_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram112_left.bind (run row30493Orientation.signs 4 0xb375983275327032))).map Grid.toRows)
private def box30493_10_gram113_run0 : Option (Grid 12) := box30493_10_gram113_run0Rows.map Grid.ofRows
private theorem box30493_10_gram113_run0_eq : (box30493_10_gram112_left.bind (run row30493Orientation.signs 4 0xb375983275327032)) = box30493_10_gram113_run0 := by decide +kernel

private theorem box30493_10_gram113_run : box30493_10_gram112_left.bind (run row30493Orientation.signs 4 0xb375983275327032) = box30493_10_gram113_run0 :=
  box30493_10_gram113_run0_eq

private def box30493_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram113_run0 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram113_left : Option (Grid 12) := box30493_10_gram113_leftRows.map Grid.ofRows
private theorem box30493_10_gram113_left_eq : splitChild? row30493Orientation.signs box30493_10_gram113_run0 0 0 3 5 (-75999894903460) false = box30493_10_gram113_left := by decide +kernel

private def box30493_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram113_run0 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram113_right : Option (Grid 12) := box30493_10_gram113_rightRows.map Grid.ofRows
private theorem box30493_10_gram113_right_eq : splitChild? row30493Orientation.signs box30493_10_gram113_run0 0 0 3 5 (-75999894903460) true = box30493_10_gram113_right := by decide +kernel

private def box30493_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram113_left.bind (run row30493Orientation.signs 21 0xa680b175a7b3a0837120a3b8a283b853b8602150a3b8b375b0758073b853875386536352605275325032))).map Grid.toRows)
private def box30493_10_gram114_run0 : Option (Grid 12) := box30493_10_gram114_run0Rows.map Grid.ofRows
private theorem box30493_10_gram114_run0_eq : (box30493_10_gram113_left.bind (run row30493Orientation.signs 21 0xa680b175a7b3a0837120a3b8a283b853b8602150a3b8b375b0758073b853875386536352605275325032)) = box30493_10_gram114_run0 := by decide +kernel

private theorem box30493_10_gram114_run : box30493_10_gram113_left.bind (run row30493Orientation.signs 21 0xa680b175a7b3a0837120a3b8a283b853b8602150a3b8b375b0758073b853875386536352605275325032) = box30493_10_gram114_run0 :=
  box30493_10_gram114_run0_eq

private def box30493_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram114_run0 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram114_left : Option (Grid 12) := box30493_10_gram114_leftRows.map Grid.ofRows
private theorem box30493_10_gram114_left_eq : splitChild? row30493Orientation.signs box30493_10_gram114_run0 0 0 2 3 (88031437726760) false = box30493_10_gram114_left := by decide +kernel

private def box30493_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram114_run0 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram114_right : Option (Grid 12) := box30493_10_gram114_rightRows.map Grid.ofRows
private theorem box30493_10_gram114_right_eq : splitChild? row30493Orientation.signs box30493_10_gram114_run0 0 0 2 3 (88031437726760) true = box30493_10_gram114_right := by decide +kernel

private def box30493_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram114_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175a6b3a5b3a1b3a0b3a0839853b86071602150a3b8a5b7b8969286b975b3756175b0759783768380739863956386537653b2538253635260527532703250323120))).map Grid.toRows)
private def box30493_10_gram115_run0 : Option (Grid 12) := box30493_10_gram115_run0Rows.map Grid.ofRows
private theorem box30493_10_gram115_run0_eq : (box30493_10_gram114_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175a6b3a5b3a1b3a0b3a0839853b86071602150a3b8a5b7b8969286b975b3756175b0759783768380739863956386537653b2538253635260527532703250323120)) = box30493_10_gram115_run0 := by decide +kernel

private def box30493_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram115_run0.bind (run row30493Orientation.signs 17 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175))).map Grid.toRows)
private def box30493_10_gram115_run32 : Option (Grid 12) := box30493_10_gram115_run32Rows.map Grid.ofRows
private theorem box30493_10_gram115_run32_eq : (box30493_10_gram115_run0.bind (run row30493Orientation.signs 17 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175)) = box30493_10_gram115_run32 := by decide +kernel

private theorem box30493_10_gram115_run : box30493_10_gram114_left.bind (run row30493Orientation.signs 49 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175a6b3a5b3a1b3a0b3a0839853b86071602150a3b8a5b7b8969286b975b3756175b0759783768380739863956386537653b2538253635260527532703250323120) = box30493_10_gram115_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175a6b3a5b3a1b3a0b3a0839853b86071602150a3b8a5b7b8969286b975b3756175b0759783768380739863956386537653b2538253635260527532703250323120 box30493_10_gram115_run0_eq (box30493_10_gram115_run32_eq)

def box30493_10_gram115 : Tree 12 := .close 49 0xb1a4a194a1b3a982b431a280b175b194a2b34391a061a05171203120a3b891756175a6b3a5b3a1b3a0b3a0839853b86071602150a3b8a5b7b8969286b975b3756175b0759783768380739863956386537653b2538253635260527532703250323120
private theorem box30493_10_gram115_checked : box30493_10_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram115_run (by decide +kernel)

private def box30493_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram114_right.bind (run row30493Orientation.signs 32 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b3985361524391a061a0414031b860b160615021503120a076b3759175b075a6b3a2b3a1b397837683807395638653b2538253215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_10_gram116_run0 : Option (Grid 12) := box30493_10_gram116_run0Rows.map Grid.ofRows
private theorem box30493_10_gram116_run0_eq : (box30493_10_gram114_right.bind (run row30493Orientation.signs 32 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b3985361524391a061a0414031b860b160615021503120a076b3759175b075a6b3a2b3a1b397837683807395638653b2538253215363526052983295327532703250323120)) = box30493_10_gram116_run0 := by decide +kernel

private def box30493_10_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram116_run0.bind (run row30493Orientation.signs 15 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b398536152))).map Grid.toRows)
private def box30493_10_gram116_run32 : Option (Grid 12) := box30493_10_gram116_run32Rows.map Grid.ofRows
private theorem box30493_10_gram116_run32_eq : (box30493_10_gram116_run0.bind (run row30493Orientation.signs 15 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b398536152)) = box30493_10_gram116_run32 := by decide +kernel

private theorem box30493_10_gram116_run : box30493_10_gram114_right.bind (run row30493Orientation.signs 47 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b3985361524391a061a0414031b860b160615021503120a076b3759175b075a6b3a2b3a1b397837683807395638653b2538253215363526052983295327532703250323120) = box30493_10_gram116_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b3985361524391a061a0414031b860b160615021503120a076b3759175b075a6b3a2b3a1b397837683807395638653b2538253215363526052983295327532703250323120 box30493_10_gram116_run0_eq (box30493_10_gram116_run32_eq)

def box30493_10_gram116 : Tree 12 := .close 47 0x81bab175b1a4a194a982b431a280a16081207120a0b89286a0b3985361524391a061a0414031b860b160615021503120a076b3759175b075a6b3a2b3a1b397837683807395638653b2538253215363526052983295327532703250323120
private theorem box30493_10_gram116_checked : box30493_10_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram116_run (by decide +kernel)

def box30493_10_gram114 : Tree 12 := .split 21 0xa680b175a7b3a0837120a3b8a283b853b8602150a3b8b375b0758073b853875386536352605275325032 2 3 (88031437726760) box30493_10_gram115 box30493_10_gram116
private theorem box30493_10_gram114_checked : box30493_10_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram114_run box30493_10_gram114_left_eq box30493_10_gram114_right_eq box30493_10_gram115_checked box30493_10_gram116_checked

private def box30493_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram113_right.bind (run row30493Orientation.signs 32 0x5481b194a2832153849281608120712031204210a3b892b69175b953b8539853b25340514031215071203120b375807395638753865374538253425321536352605275325032))).map Grid.toRows)
private def box30493_10_gram117_run0 : Option (Grid 12) := box30493_10_gram117_run0Rows.map Grid.ofRows
private theorem box30493_10_gram117_run0_eq : (box30493_10_gram113_right.bind (run row30493Orientation.signs 32 0x5481b194a2832153849281608120712031204210a3b892b69175b953b8539853b25340514031215071203120b375807395638753865374538253425321536352605275325032)) = box30493_10_gram117_run0 := by decide +kernel

private def box30493_10_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram117_run0.bind (run row30493Orientation.signs 3 0x5481b194a283))).map Grid.toRows)
private def box30493_10_gram117_run32 : Option (Grid 12) := box30493_10_gram117_run32Rows.map Grid.ofRows
private theorem box30493_10_gram117_run32_eq : (box30493_10_gram117_run0.bind (run row30493Orientation.signs 3 0x5481b194a283)) = box30493_10_gram117_run32 := by decide +kernel

private theorem box30493_10_gram117_run : box30493_10_gram113_right.bind (run row30493Orientation.signs 35 0x5481b194a2832153849281608120712031204210a3b892b69175b953b8539853b25340514031215071203120b375807395638753865374538253425321536352605275325032) = box30493_10_gram117_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x5481b194a2832153849281608120712031204210a3b892b69175b953b8539853b25340514031215071203120b375807395638753865374538253425321536352605275325032 box30493_10_gram117_run0_eq (box30493_10_gram117_run32_eq)

private def box30493_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram117_run32 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram117_left : Option (Grid 12) := box30493_10_gram117_leftRows.map Grid.ofRows
private theorem box30493_10_gram117_left_eq : splitChild? row30493Orientation.signs box30493_10_gram117_run32 0 0 2 3 (88031437726760) false = box30493_10_gram117_left := by decide +kernel

private def box30493_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram117_run32 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram117_right : Option (Grid 12) := box30493_10_gram117_rightRows.map Grid.ofRows
private theorem box30493_10_gram117_right_eq : splitChild? row30493Orientation.signs box30493_10_gram117_run32 0 0 2 3 (88031437726760) true = box30493_10_gram117_right := by decide +kernel

private def box30493_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram117_left.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160b450215081207120a3b87498b896b975b375b17591756175b07597838073b5639563b263b0638753865376538253715321536352605275327032503240313120))).map Grid.toRows)
private def box30493_10_gram118_run0 : Option (Grid 12) := box30493_10_gram118_run0Rows.map Grid.ofRows
private theorem box30493_10_gram118_run0_eq : (box30493_10_gram117_left.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160b450215081207120a3b87498b896b975b375b17591756175b07597838073b5639563b263b0638753865376538253715321536352605275327032503240313120)) = box30493_10_gram118_run0 := by decide +kernel

private def box30493_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram118_run0.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160))).map Grid.toRows)
private def box30493_10_gram118_run32 : Option (Grid 12) := box30493_10_gram118_run32Rows.map Grid.ofRows
private theorem box30493_10_gram118_run32_eq : (box30493_10_gram118_run0.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160)) = box30493_10_gram118_run32 := by decide +kernel

private def box30493_10_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram118_run32.bind (run row30493Orientation.signs 7 0x51b771b5b1a4a194a1b3b4534392))).map Grid.toRows)
private def box30493_10_gram118_run64 : Option (Grid 12) := box30493_10_gram118_run64Rows.map Grid.ofRows
private theorem box30493_10_gram118_run64_eq : (box30493_10_gram118_run32.bind (run row30493Orientation.signs 7 0x51b771b5b1a4a194a1b3b4534392)) = box30493_10_gram118_run64 := by decide +kernel

private theorem box30493_10_gram118_run : box30493_10_gram117_left.bind (run row30493Orientation.signs 71 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160b450215081207120a3b87498b896b975b375b17591756175b07597838073b5639563b263b0638753865376538253715321536352605275327032503240313120) = box30493_10_gram118_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160b450215081207120a3b87498b896b975b375b17591756175b07597838073b5639563b263b0638753865376538253715321536352605275327032503240313120 box30493_10_gram118_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160 box30493_10_gram118_run32_eq (box30493_10_gram118_run64_eq))

def box30493_10_gram118 : Tree 12 := .close 71 0x51b771b5b1a4a194a1b3b4534392a982a281547174314231816081207120312074baa7b8a3b892b6b896b17591756175a2b3a1b3b953985397537453439274824391b48142815471b86081607160b450215081207120a3b87498b896b975b375b17591756175b07597838073b5639563b263b0638753865376538253715321536352605275327032503240313120
private theorem box30493_10_gram118_checked : box30493_10_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram118_run (by decide +kernel)

private def box30493_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram117_right.bind (run row30493Orientation.signs 32 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392b571543142317120312092869175b194b9539853b453748243914281716021503120917597839563875386537653215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_10_gram119_run0 : Option (Grid 12) := box30493_10_gram119_run0Rows.map Grid.ofRows
private theorem box30493_10_gram119_run0_eq : (box30493_10_gram117_right.bind (run row30493Orientation.signs 32 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392b571543142317120312092869175b194b9539853b453748243914281716021503120917597839563875386537653215363526052983295327532703250323120)) = box30493_10_gram119_run0 := by decide +kernel

private def box30493_10_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram119_run0.bind (run row30493Orientation.signs 18 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392))).map Grid.toRows)
private def box30493_10_gram119_run32 : Option (Grid 12) := box30493_10_gram119_run32Rows.map Grid.ofRows
private theorem box30493_10_gram119_run32_eq : (box30493_10_gram119_run0.bind (run row30493Orientation.signs 18 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392)) = box30493_10_gram119_run32 := by decide +kernel

private theorem box30493_10_gram119_run : box30493_10_gram117_right.bind (run row30493Orientation.signs 50 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392b571543142317120312092869175b194b9539853b453748243914281716021503120917597839563875386537653215363526052983295327532703250323120) = box30493_10_gram119_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392b571543142317120312092869175b194b9539853b453748243914281716021503120917597839563875386537653215363526052983295327532703250323120 box30493_10_gram119_run0_eq (box30493_10_gram119_run32_eq)

def box30493_10_gram119 : Tree 12 := .close 50 0xb194b954b953b4534392b571547142317120312074b5b375b175b194b453745321534392b571543142317120312092869175b194b9539853b453748243914281716021503120917597839563875386537653215363526052983295327532703250323120
private theorem box30493_10_gram119_checked : box30493_10_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram119_run (by decide +kernel)

def box30493_10_gram117 : Tree 12 := .split 35 0x5481b194a2832153849281608120712031204210a3b892b69175b953b8539853b25340514031215071203120b375807395638753865374538253425321536352605275325032 2 3 (88031437726760) box30493_10_gram118 box30493_10_gram119
private theorem box30493_10_gram117_checked : box30493_10_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram117_run box30493_10_gram117_left_eq box30493_10_gram117_right_eq box30493_10_gram118_checked box30493_10_gram119_checked

def box30493_10_gram113 : Tree 12 := .split 4 0xb375983275327032 3 5 (-75999894903460) box30493_10_gram114 box30493_10_gram117
private theorem box30493_10_gram113_checked : box30493_10_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram113_run box30493_10_gram113_left_eq box30493_10_gram113_right_eq box30493_10_gram114_checked box30493_10_gram117_checked

private def box30493_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram112_right.bind (run row30493Orientation.signs 6 0x403131202153983295327032))).map Grid.toRows)
private def box30493_10_gram120_run0 : Option (Grid 12) := box30493_10_gram120_run0Rows.map Grid.ofRows
private theorem box30493_10_gram120_run0_eq : (box30493_10_gram112_right.bind (run row30493Orientation.signs 6 0x403131202153983295327032)) = box30493_10_gram120_run0 := by decide +kernel

private theorem box30493_10_gram120_run : box30493_10_gram112_right.bind (run row30493Orientation.signs 6 0x403131202153983295327032) = box30493_10_gram120_run0 :=
  box30493_10_gram120_run0_eq

private def box30493_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram120_run0 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram120_left : Option (Grid 12) := box30493_10_gram120_leftRows.map Grid.ofRows
private theorem box30493_10_gram120_left_eq : splitChild? row30493Orientation.signs box30493_10_gram120_run0 0 0 3 5 (-75999894903460) false = box30493_10_gram120_left := by decide +kernel

private def box30493_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram120_run0 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram120_right : Option (Grid 12) := box30493_10_gram120_rightRows.map Grid.ofRows
private theorem box30493_10_gram120_right_eq : splitChild? row30493Orientation.signs box30493_10_gram120_run0 0 0 3 5 (-75999894903460) true = box30493_10_gram120_right := by decide +kernel

private def box30493_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram120_left.bind (run row30493Orientation.signs 32 0xa061a6b3a1b36153a041a6b0b175a1b3a0414031a68071203120b175a7b3a1b3a083215371203120a3b8b853b375b175b075807387538653b153215363526052753250327120))).map Grid.toRows)
private def box30493_10_gram121_run0 : Option (Grid 12) := box30493_10_gram121_run0Rows.map Grid.ofRows
private theorem box30493_10_gram121_run0_eq : (box30493_10_gram120_left.bind (run row30493Orientation.signs 32 0xa061a6b3a1b36153a041a6b0b175a1b3a0414031a68071203120b175a7b3a1b3a083215371203120a3b8b853b375b175b075807387538653b153215363526052753250327120)) = box30493_10_gram121_run0 := by decide +kernel

private def box30493_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram121_run0.bind (run row30493Orientation.signs 3 0xa061a6b3a1b3))).map Grid.toRows)
private def box30493_10_gram121_run32 : Option (Grid 12) := box30493_10_gram121_run32Rows.map Grid.ofRows
private theorem box30493_10_gram121_run32_eq : (box30493_10_gram121_run0.bind (run row30493Orientation.signs 3 0xa061a6b3a1b3)) = box30493_10_gram121_run32 := by decide +kernel

private theorem box30493_10_gram121_run : box30493_10_gram120_left.bind (run row30493Orientation.signs 35 0xa061a6b3a1b36153a041a6b0b175a1b3a0414031a68071203120b175a7b3a1b3a083215371203120a3b8b853b375b175b075807387538653b153215363526052753250327120) = box30493_10_gram121_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xa061a6b3a1b36153a041a6b0b175a1b3a0414031a68071203120b175a7b3a1b3a083215371203120a3b8b853b375b175b075807387538653b153215363526052753250327120 box30493_10_gram121_run0_eq (box30493_10_gram121_run32_eq)

private def box30493_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram121_run32 0 0 2 3 (97820009859454) false).map Grid.toRows)
private def box30493_10_gram121_left : Option (Grid 12) := box30493_10_gram121_leftRows.map Grid.ofRows
private theorem box30493_10_gram121_left_eq : splitChild? row30493Orientation.signs box30493_10_gram121_run32 0 0 2 3 (97820009859454) false = box30493_10_gram121_left := by decide +kernel

private def box30493_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram121_run32 0 0 2 3 (97820009859454) true).map Grid.toRows)
private def box30493_10_gram121_right : Option (Grid 12) := box30493_10_gram121_rightRows.map Grid.ofRows
private theorem box30493_10_gram121_right_eq : splitChild? row30493Orientation.signs box30493_10_gram121_run32 0 0 2 3 (97820009859454) true = box30493_10_gram121_right := by decide +kernel

private def box30493_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram121_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975b37591756175b0759853a061a6b0b280b860a760b560812071209286a076b0759783768380739863956387538653765382536153215363526052753270325032))).map Grid.toRows)
private def box30493_10_gram122_run0 : Option (Grid 12) := box30493_10_gram122_run0Rows.map Grid.ofRows
private theorem box30493_10_gram122_run0_eq : (box30493_10_gram121_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975b37591756175b0759853a061a6b0b280b860a760b560812071209286a076b0759783768380739863956387538653765382536153215363526052753270325032)) = box30493_10_gram122_run0 := by decide +kernel

private def box30493_10_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram122_run0.bind (run row30493Orientation.signs 18 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975))).map Grid.toRows)
private def box30493_10_gram122_run32 : Option (Grid 12) := box30493_10_gram122_run32Rows.map Grid.ofRows
private theorem box30493_10_gram122_run32_eq : (box30493_10_gram122_run0.bind (run row30493Orientation.signs 18 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975)) = box30493_10_gram122_run32 := by decide +kernel

private theorem box30493_10_gram122_run : box30493_10_gram121_left.bind (run row30493Orientation.signs 50 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975b37591756175b0759853a061a6b0b280b860a760b560812071209286a076b0759783768380739863956387538653765382536153215363526052753270325032) = box30493_10_gram122_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975b37591756175b0759853a061a6b0b280b860a760b560812071209286a076b0759783768380739863956387538653765382536153215363526052753270325032 box30493_10_gram122_run0_eq (box30493_10_gram122_run32_eq)

def box30493_10_gram122 : Tree 12 := .close 50 0x81baa185b175b194a194a5b3a982a380a280b860b5608160a3b8a0b8b0a8a2b7a076b975b37591756175b0759853a061a6b0b280b860a760b560812071209286a076b0759783768380739863956387538653765382536153215363526052753270325032
private theorem box30493_10_gram122_checked : box30493_10_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram122_run (by decide +kernel)

private def box30493_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram121_right.bind (run row30493Orientation.signs 24 0x638586b0b8a0b0a8b075a061a6b0b860b560a076b075a6b3768380738753865376536153635260527532703250323120))).map Grid.toRows)
private def box30493_10_gram123_run0 : Option (Grid 12) := box30493_10_gram123_run0Rows.map Grid.ofRows
private theorem box30493_10_gram123_run0_eq : (box30493_10_gram121_right.bind (run row30493Orientation.signs 24 0x638586b0b8a0b0a8b075a061a6b0b860b560a076b075a6b3768380738753865376536153635260527532703250323120)) = box30493_10_gram123_run0 := by decide +kernel

private theorem box30493_10_gram123_run : box30493_10_gram121_right.bind (run row30493Orientation.signs 24 0x638586b0b8a0b0a8b075a061a6b0b860b560a076b075a6b3768380738753865376536153635260527532703250323120) = box30493_10_gram123_run0 :=
  box30493_10_gram123_run0_eq

def box30493_10_gram123 : Tree 12 := .close 24 0x638586b0b8a0b0a8b075a061a6b0b860b560a076b075a6b3768380738753865376536153635260527532703250323120
private theorem box30493_10_gram123_checked : box30493_10_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram121_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram123_run (by decide +kernel)

def box30493_10_gram121 : Tree 12 := .split 35 0xa061a6b3a1b36153a041a6b0b175a1b3a0414031a68071203120b175a7b3a1b3a083215371203120a3b8b853b375b175b075807387538653b153215363526052753250327120 2 3 (97820009859454) box30493_10_gram122 box30493_10_gram123
private theorem box30493_10_gram121_checked : box30493_10_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram121_run box30493_10_gram121_left_eq box30493_10_gram121_right_eq box30493_10_gram122_checked box30493_10_gram123_checked

private def box30493_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram120_right.bind (run row30493Orientation.signs 32 0xa760a061a6b3a6b0a041a1b3a083438254818120712064104210a3b8b8539853b153815361532153849240514031a680812031204210b375b0757683807395638753865376538253425321536352605275325032))).map Grid.toRows)
private def box30493_10_gram124_run0 : Option (Grid 12) := box30493_10_gram124_run0Rows.map Grid.ofRows
private theorem box30493_10_gram124_run0_eq : (box30493_10_gram120_right.bind (run row30493Orientation.signs 32 0xa760a061a6b3a6b0a041a1b3a083438254818120712064104210a3b8b8539853b153815361532153849240514031a680812031204210b375b0757683807395638753865376538253425321536352605275325032)) = box30493_10_gram124_run0 := by decide +kernel

private def box30493_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram124_run0.bind (run row30493Orientation.signs 10 0xa760a061a6b3a6b0a041a1b3a083438254818120))).map Grid.toRows)
private def box30493_10_gram124_run32 : Option (Grid 12) := box30493_10_gram124_run32Rows.map Grid.ofRows
private theorem box30493_10_gram124_run32_eq : (box30493_10_gram124_run0.bind (run row30493Orientation.signs 10 0xa760a061a6b3a6b0a041a1b3a083438254818120)) = box30493_10_gram124_run32 := by decide +kernel

private theorem box30493_10_gram124_run : box30493_10_gram120_right.bind (run row30493Orientation.signs 42 0xa760a061a6b3a6b0a041a1b3a083438254818120712064104210a3b8b8539853b153815361532153849240514031a680812031204210b375b0757683807395638753865376538253425321536352605275325032) = box30493_10_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xa760a061a6b3a6b0a041a1b3a083438254818120712064104210a3b8b8539853b153815361532153849240514031a680812031204210b375b0757683807395638753865376538253425321536352605275325032 box30493_10_gram124_run0_eq (box30493_10_gram124_run32_eq)

private def box30493_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram124_run32 0 0 2 3 (97820009859454) false).map Grid.toRows)
private def box30493_10_gram124_left : Option (Grid 12) := box30493_10_gram124_leftRows.map Grid.ofRows
private theorem box30493_10_gram124_left_eq : splitChild? row30493Orientation.signs box30493_10_gram124_run32 0 0 2 3 (97820009859454) false = box30493_10_gram124_left := by decide +kernel

private def box30493_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram124_run32 0 0 2 3 (97820009859454) true).map Grid.toRows)
private def box30493_10_gram124_right : Option (Grid 12) := box30493_10_gram124_rightRows.map Grid.ofRows
private theorem box30493_10_gram124_right_eq : splitChild? row30493Orientation.signs box30493_10_gram124_run32 0 0 2 3 (97820009859454) true = box30493_10_gram124_right := by decide +kernel

private def box30493_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram124_left.bind (run row30493Orientation.signs 32 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b860745021507120312074baa087b496a076b975b37591756175b075a6b3749397837683807398639563875386537653b2538253715321536352605275327032503254313120))).map Grid.toRows)
private def box30493_10_gram125_run0 : Option (Grid 12) := box30493_10_gram125_run0Rows.map Grid.ofRows
private theorem box30493_10_gram125_run0_eq : (box30493_10_gram124_left.bind (run row30493Orientation.signs 32 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b860745021507120312074baa087b496a076b975b37591756175b075a6b3749397837683807398639563875386537653b2538253715321536352605275327032503254313120)) = box30493_10_gram125_run0 := by decide +kernel

private def box30493_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram125_run0.bind (run row30493Orientation.signs 32 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b86074502150))).map Grid.toRows)
private def box30493_10_gram125_run32 : Option (Grid 12) := box30493_10_gram125_run32Rows.map Grid.ofRows
private theorem box30493_10_gram125_run32_eq : (box30493_10_gram125_run0.bind (run row30493Orientation.signs 32 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b86074502150)) = box30493_10_gram125_run32 := by decide +kernel

private def box30493_10_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram125_run32.bind (run row30493Orientation.signs 11 0x821081baa1b7219792b6b89671b5b975b17591b4b594))).map Grid.toRows)
private def box30493_10_gram125_run64 : Option (Grid 12) := box30493_10_gram125_run64Rows.map Grid.ofRows
private theorem box30493_10_gram125_run64_eq : (box30493_10_gram125_run32.bind (run row30493Orientation.signs 11 0x821081baa1b7219792b6b89671b5b975b17591b4b594)) = box30493_10_gram125_run64 := by decide +kernel

private theorem box30493_10_gram125_run : box30493_10_gram124_left.bind (run row30493Orientation.signs 75 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b860745021507120312074baa087b496a076b975b37591756175b075a6b3749397837683807398639563875386537653b2538253715321536352605275327032503254313120) = box30493_10_gram125_run64 :=
  run_from_eq row30493Orientation.signs 32 43 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b860745021507120312074baa087b496a076b975b37591756175b075a6b3749397837683807398639563875386537653b2538253715321536352605275327032503254313120 box30493_10_gram125_run0_eq (run_from_eq row30493Orientation.signs 32 11 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b86074502150 box30493_10_gram125_run32_eq (box30493_10_gram125_run64_eq))

def box30493_10_gram125 : Tree 12 := .close 75 0x821081baa1b7219792b6b89671b5b975b17591b4b594b194a194b954b953b4534392a982b5715471a2807120421040baa0b8a2b7928674b5b1759175b1a49853b4532153749143915471a0614051a6b0b860745021507120312074baa087b496a076b975b37591756175b075a6b3749397837683807398639563875386537653b2538253715321536352605275327032503254313120
private theorem box30493_10_gram125_checked : box30493_10_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram124_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram125_run (by decide +kernel)

private def box30493_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram124_right.bind (run row30493Orientation.signs 32 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280b860b56074507120312074baa087b496b276a076b9759175b0757493978376838073956387538653715361532153635260529832953275327032503254313120))).map Grid.toRows)
private def box30493_10_gram126_run0 : Option (Grid 12) := box30493_10_gram126_run0Rows.map Grid.ofRows
private theorem box30493_10_gram126_run0_eq : (box30493_10_gram124_right.bind (run row30493Orientation.signs 32 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280b860b56074507120312074baa087b496b276a076b9759175b0757493978376838073956387538653715361532153635260529832953275327032503254313120)) = box30493_10_gram126_run0 := by decide +kernel

private def box30493_10_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram126_run0.bind (run row30493Orientation.signs 32 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280))).map Grid.toRows)
private def box30493_10_gram126_run32 : Option (Grid 12) := box30493_10_gram126_run32Rows.map Grid.ofRows
private theorem box30493_10_gram126_run32_eq : (box30493_10_gram126_run0.bind (run row30493Orientation.signs 32 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280)) = box30493_10_gram126_run32 := by decide +kernel

private def box30493_10_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram126_run32.bind (run row30493Orientation.signs 6 0x31a63196a3866385618591b4))).map Grid.toRows)
private def box30493_10_gram126_run64 : Option (Grid 12) := box30493_10_gram126_run64Rows.map Grid.ofRows
private theorem box30493_10_gram126_run64_eq : (box30493_10_gram126_run32.bind (run row30493Orientation.signs 6 0x31a63196a3866385618591b4)) = box30493_10_gram126_run64 := by decide +kernel

private theorem box30493_10_gram126_run : box30493_10_gram124_right.bind (run row30493Orientation.signs 70 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280b860b56074507120312074baa087b496b276a076b9759175b0757493978376838073956387538653715361532153635260529832953275327032503254313120) = box30493_10_gram126_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280b860b56074507120312074baa087b496b276a076b9759175b0757493978376838073956387538653715361532153635260529832953275327032503254313120 box30493_10_gram126_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280 box30493_10_gram126_run32_eq (box30493_10_gram126_run64_eq))

def box30493_10_gram126 : Tree 12 := .close 70 0x31a63196a3866385618591b4b954b583b953b453815343925471a6b086b0b8a0a680b560b16081207120421040baa0b8b0a892b674b5b975b475b375b075215374915471a0614051a6b0b280b860b56074507120312074baa087b496b276a076b9759175b0757493978376838073956387538653715361532153635260529832953275327032503254313120
private theorem box30493_10_gram126_checked : box30493_10_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram126_run (by decide +kernel)

def box30493_10_gram124 : Tree 12 := .split 42 0xa760a061a6b3a6b0a041a1b3a083438254818120712064104210a3b8b8539853b153815361532153849240514031a680812031204210b375b0757683807395638753865376538253425321536352605275325032 2 3 (97820009859454) box30493_10_gram125 box30493_10_gram126
private theorem box30493_10_gram124_checked : box30493_10_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram124_run box30493_10_gram124_left_eq box30493_10_gram124_right_eq box30493_10_gram125_checked box30493_10_gram126_checked

def box30493_10_gram120 : Tree 12 := .split 6 0x403131202153983295327032 3 5 (-75999894903460) box30493_10_gram121 box30493_10_gram124
private theorem box30493_10_gram120_checked : box30493_10_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram112_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram120_run box30493_10_gram120_left_eq box30493_10_gram120_right_eq box30493_10_gram121_checked box30493_10_gram124_checked

def box30493_10_gram112 : Tree 12 := .split 2 0x87208253 2 3 (92925723793107) box30493_10_gram113 box30493_10_gram120
theorem box30493_10_gram112_checked : box30493_10_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram112_run box30493_10_gram112_left_eq box30493_10_gram112_right_eq box30493_10_gram113_checked box30493_10_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
