module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram0_right.bind (run row21995Orientation.signs 15 0x7185502121303210215321303210215321303210215321303210215398b1))).map Grid.toRows)
private def box21995_1_gram34_run0 : Option (Grid 12) := box21995_1_gram34_run0Rows.map Grid.ofRows
private theorem box21995_1_gram34_run0_eq : (box21995_1_gram0_right.bind (run row21995Orientation.signs 15 0x7185502121303210215321303210215321303210215321303210215398b1)) = box21995_1_gram34_run0 := by decide +kernel

private theorem box21995_1_gram34_run : box21995_1_gram0_right.bind (run row21995Orientation.signs 15 0x7185502121303210215321303210215321303210215321303210215398b1) = box21995_1_gram34_run0 :=
  box21995_1_gram34_run0_eq

private def box21995_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram34_run0 0 0 1 11 (157065249771694) false).map Grid.toRows)
private def box21995_1_gram34_left : Option (Grid 12) := box21995_1_gram34_leftRows.map Grid.ofRows
private theorem box21995_1_gram34_left_eq : splitChild? row21995Orientation.signs box21995_1_gram34_run0 0 0 1 11 (157065249771694) false = box21995_1_gram34_left := by decide +kernel

private def box21995_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram34_run0 0 0 1 11 (157065249771694) true).map Grid.toRows)
private def box21995_1_gram34_right : Option (Grid 12) := box21995_1_gram34_rightRows.map Grid.ofRows
private theorem box21995_1_gram34_right_eq : splitChild? row21995Orientation.signs box21995_1_gram34_run0 0 0 1 11 (157065249771694) true = box21995_1_gram34_right := by decide +kernel

private theorem box21995_1_gram35_run : box21995_1_gram34_left.bind (run row21995Orientation.signs 0 0x0) = box21995_1_gram34_left :=
  run_from_zero row21995Orientation.signs 0 box21995_1_gram34_left

private def box21995_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram34_left 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box21995_1_gram35_left : Option (Grid 12) := box21995_1_gram35_leftRows.map Grid.ofRows
private theorem box21995_1_gram35_left_eq : splitChild? row21995Orientation.signs box21995_1_gram34_left 0 0 0 5 (161330786046403) false = box21995_1_gram35_left := by decide +kernel

private def box21995_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram34_left 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box21995_1_gram35_right : Option (Grid 12) := box21995_1_gram35_rightRows.map Grid.ofRows
private theorem box21995_1_gram35_right_eq : splitChild? row21995Orientation.signs box21995_1_gram34_left 0 0 0 5 (161330786046403) true = box21995_1_gram35_right := by decide +kernel

private def box21995_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram35_left.bind (run row21995Orientation.signs 32 0x7541547074bab753715370537532713270324091b32191b0b490b390215021305310321073857532b251b0515021215021305320321073857532502121505310))).map Grid.toRows)
private def box21995_1_gram36_run0 : Option (Grid 12) := box21995_1_gram36_run0Rows.map Grid.ofRows
private theorem box21995_1_gram36_run0_eq : (box21995_1_gram35_left.bind (run row21995Orientation.signs 32 0x7541547074bab753715370537532713270324091b32191b0b490b390215021305310321073857532b251b0515021215021305320321073857532502121505310)) = box21995_1_gram36_run0 := by decide +kernel

private theorem box21995_1_gram36_run : box21995_1_gram35_left.bind (run row21995Orientation.signs 32 0x7541547074bab753715370537532713270324091b32191b0b490b390215021305310321073857532b251b0515021215021305320321073857532502121505310) = box21995_1_gram36_run0 :=
  box21995_1_gram36_run0_eq

def box21995_1_gram36 : Tree 12 := .close 32 0x7541547074bab753715370537532713270324091b32191b0b490b390215021305310321073857532b251b0515021215021305320321073857532502121505310
private theorem box21995_1_gram36_checked : box21995_1_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram36_run (by decide +kernel)

private def box21995_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram35_right.bind (run row21995Orientation.signs 15 0x321073852153753221303210738521537532213032107385753221535310))).map Grid.toRows)
private def box21995_1_gram37_run0 : Option (Grid 12) := box21995_1_gram37_run0Rows.map Grid.ofRows
private theorem box21995_1_gram37_run0_eq : (box21995_1_gram35_right.bind (run row21995Orientation.signs 15 0x321073852153753221303210738521537532213032107385753221535310)) = box21995_1_gram37_run0 := by decide +kernel

private theorem box21995_1_gram37_run : box21995_1_gram35_right.bind (run row21995Orientation.signs 15 0x321073852153753221303210738521537532213032107385753221535310) = box21995_1_gram37_run0 :=
  box21995_1_gram37_run0_eq

private def box21995_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram37_run0 0 0 1 11 (133334497181351) false).map Grid.toRows)
private def box21995_1_gram37_left : Option (Grid 12) := box21995_1_gram37_leftRows.map Grid.ofRows
private theorem box21995_1_gram37_left_eq : splitChild? row21995Orientation.signs box21995_1_gram37_run0 0 0 1 11 (133334497181351) false = box21995_1_gram37_left := by decide +kernel

private def box21995_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram37_run0 0 0 1 11 (133334497181351) true).map Grid.toRows)
private def box21995_1_gram37_right : Option (Grid 12) := box21995_1_gram37_rightRows.map Grid.ofRows
private theorem box21995_1_gram37_right_eq : splitChild? row21995Orientation.signs box21995_1_gram37_run0 0 0 1 11 (133334497181351) true = box21995_1_gram37_right := by decide +kernel

private def box21995_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram37_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_1_gram38_run0 : Option (Grid 12) := box21995_1_gram38_run0Rows.map Grid.ofRows
private theorem box21995_1_gram38_run0_eq : (box21995_1_gram37_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_1_gram38_run0 := by decide +kernel

private theorem box21995_1_gram38_run : box21995_1_gram37_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_1_gram38_run0 :=
  box21995_1_gram38_run0_eq

private def box21995_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram38_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box21995_1_gram38_left : Option (Grid 12) := box21995_1_gram38_leftRows.map Grid.ofRows
private theorem box21995_1_gram38_left_eq : splitChild? row21995Orientation.signs box21995_1_gram38_run0 0 0 0 5 (182928770499391) false = box21995_1_gram38_left := by decide +kernel

private def box21995_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram38_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box21995_1_gram38_right : Option (Grid 12) := box21995_1_gram38_rightRows.map Grid.ofRows
private theorem box21995_1_gram38_right_eq : splitChild? row21995Orientation.signs box21995_1_gram38_run0 0 0 0 5 (182928770499391) true = box21995_1_gram38_right := by decide +kernel

private def box21995_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram38_left.bind (run row21995Orientation.signs 32 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532749140919781b4609460321074ba738571859783b7537453753254b1a891409191b0b690b490b390b460213032107385715380537532b351b051805121505310))).map Grid.toRows)
private def box21995_1_gram39_run0 : Option (Grid 12) := box21995_1_gram39_run0Rows.map Grid.ofRows
private theorem box21995_1_gram39_run0_eq : (box21995_1_gram38_left.bind (run row21995Orientation.signs 32 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532749140919781b4609460321074ba738571859783b7537453753254b1a891409191b0b690b490b390b460213032107385715380537532b351b051805121505310)) = box21995_1_gram39_run0 := by decide +kernel

private def box21995_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram39_run0.bind (run row21995Orientation.signs 27 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532))).map Grid.toRows)
private def box21995_1_gram39_run32 : Option (Grid 12) := box21995_1_gram39_run32Rows.map Grid.ofRows
private theorem box21995_1_gram39_run32_eq : (box21995_1_gram39_run0.bind (run row21995Orientation.signs 27 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532)) = box21995_1_gram39_run32 := by decide +kernel

private theorem box21995_1_gram39_run : box21995_1_gram38_left.bind (run row21995Orientation.signs 59 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532749140919781b4609460321074ba738571859783b7537453753254b1a891409191b0b690b490b390b460213032107385715380537532b351b051805121505310) = box21995_1_gram39_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532749140919781b4609460321074ba738571859783b7537453753254b1a891409191b0b690b490b390b460213032107385715380537532b351b051805121505310 box21995_1_gram39_run0_eq (box21995_1_gram39_run32_eq)

def box21995_1_gram39 : Tree 12 := .close 59 0x9741943174ba97b871854375b7a47194b7537453978154819841b341b4608475437575328410321074ba84a77385b753715321537532749140919781b4609460321074ba738571859783b7537453753254b1a891409191b0b690b490b390b460213032107385715380537532b351b051805121505310
private theorem box21995_1_gram39_checked : box21995_1_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram39_run (by decide +kernel)

private def box21995_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram38_right.bind (run row21995Orientation.signs 13 0x32107385215375323210738521537532b4603210215321505310))).map Grid.toRows)
private def box21995_1_gram40_run0 : Option (Grid 12) := box21995_1_gram40_run0Rows.map Grid.ofRows
private theorem box21995_1_gram40_run0_eq : (box21995_1_gram38_right.bind (run row21995Orientation.signs 13 0x32107385215375323210738521537532b4603210215321505310)) = box21995_1_gram40_run0 := by decide +kernel

private theorem box21995_1_gram40_run : box21995_1_gram38_right.bind (run row21995Orientation.signs 13 0x32107385215375323210738521537532b4603210215321505310) = box21995_1_gram40_run0 :=
  box21995_1_gram40_run0_eq

private def box21995_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram40_run0 0 0 1 11 (121469120886180) false).map Grid.toRows)
private def box21995_1_gram40_left : Option (Grid 12) := box21995_1_gram40_leftRows.map Grid.ofRows
private theorem box21995_1_gram40_left_eq : splitChild? row21995Orientation.signs box21995_1_gram40_run0 0 0 1 11 (121469120886180) false = box21995_1_gram40_left := by decide +kernel

private def box21995_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram40_run0 0 0 1 11 (121469120886180) true).map Grid.toRows)
private def box21995_1_gram40_right : Option (Grid 12) := box21995_1_gram40_rightRows.map Grid.ofRows
private theorem box21995_1_gram40_right_eq : splitChild? row21995Orientation.signs box21995_1_gram40_run0 0 0 1 11 (121469120886180) true = box21995_1_gram40_right := by decide +kernel

private def box21995_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram40_left.bind (run row21995Orientation.signs 18 0x437574ba9783b7537532738575327385753254b1b46073857532b69073857532b351b051))).map Grid.toRows)
private def box21995_1_gram41_run0 : Option (Grid 12) := box21995_1_gram41_run0Rows.map Grid.ofRows
private theorem box21995_1_gram41_run0_eq : (box21995_1_gram40_left.bind (run row21995Orientation.signs 18 0x437574ba9783b7537532738575327385753254b1b46073857532b69073857532b351b051)) = box21995_1_gram41_run0 := by decide +kernel

private theorem box21995_1_gram41_run : box21995_1_gram40_left.bind (run row21995Orientation.signs 18 0x437574ba9783b7537532738575327385753254b1b46073857532b69073857532b351b051) = box21995_1_gram41_run0 :=
  box21995_1_gram41_run0_eq

private def box21995_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram41_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box21995_1_gram41_left : Option (Grid 12) := box21995_1_gram41_leftRows.map Grid.ofRows
private theorem box21995_1_gram41_left_eq : splitChild? row21995Orientation.signs box21995_1_gram41_run0 0 0 0 5 (193727762725885) false = box21995_1_gram41_left := by decide +kernel

private def box21995_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram41_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box21995_1_gram41_right : Option (Grid 12) := box21995_1_gram41_rightRows.map Grid.ofRows
private theorem box21995_1_gram41_right_eq : splitChild? row21995Orientation.signs box21995_1_gram41_run0 0 0 0 5 (193727762725885) true = box21995_1_gram41_right := by decide +kernel

private def box21995_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram41_left.bind (run row21995Orientation.signs 29 0xb790b740974074ba97b8b4a7b7a4705474534372753242b15471b741b460321074bab7537453715375327132b351b05154314231325021505310))).map Grid.toRows)
private def box21995_1_gram42_run0 : Option (Grid 12) := box21995_1_gram42_run0Rows.map Grid.ofRows
private theorem box21995_1_gram42_run0_eq : (box21995_1_gram41_left.bind (run row21995Orientation.signs 29 0xb790b740974074ba97b8b4a7b7a4705474534372753242b15471b741b460321074bab7537453715375327132b351b05154314231325021505310)) = box21995_1_gram42_run0 := by decide +kernel

private theorem box21995_1_gram42_run : box21995_1_gram41_left.bind (run row21995Orientation.signs 29 0xb790b740974074ba97b8b4a7b7a4705474534372753242b15471b741b460321074bab7537453715375327132b351b05154314231325021505310) = box21995_1_gram42_run0 :=
  box21995_1_gram42_run0_eq

def box21995_1_gram42 : Tree 12 := .close 29 0xb790b740974074ba97b8b4a7b7a4705474534372753242b15471b741b460321074bab7537453715375327132b351b05154314231325021505310
private theorem box21995_1_gram42_checked : box21995_1_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram42_run (by decide +kernel)

private def box21995_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram41_right.bind (run row21995Orientation.signs 32 0xb4a7b7a474534372753242b1749197815471b4514351b251b7415431423191b0b460321074ba97b87385437598b3b75374537153215375327132b351b0515431325021505310))).map Grid.toRows)
private def box21995_1_gram43_run0 : Option (Grid 12) := box21995_1_gram43_run0Rows.map Grid.ofRows
private theorem box21995_1_gram43_run0_eq : (box21995_1_gram41_right.bind (run row21995Orientation.signs 32 0xb4a7b7a474534372753242b1749197815471b4514351b251b7415431423191b0b460321074ba97b87385437598b3b75374537153215375327132b351b0515431325021505310)) = box21995_1_gram43_run0 := by decide +kernel

private def box21995_1_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram43_run0.bind (run row21995Orientation.signs 3 0xb4a7b7a47453))).map Grid.toRows)
private def box21995_1_gram43_run32 : Option (Grid 12) := box21995_1_gram43_run32Rows.map Grid.ofRows
private theorem box21995_1_gram43_run32_eq : (box21995_1_gram43_run0.bind (run row21995Orientation.signs 3 0xb4a7b7a47453)) = box21995_1_gram43_run32 := by decide +kernel

private theorem box21995_1_gram43_run : box21995_1_gram41_right.bind (run row21995Orientation.signs 35 0xb4a7b7a474534372753242b1749197815471b4514351b251b7415431423191b0b460321074ba97b87385437598b3b75374537153215375327132b351b0515431325021505310) = box21995_1_gram43_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb4a7b7a474534372753242b1749197815471b4514351b251b7415431423191b0b460321074ba97b87385437598b3b75374537153215375327132b351b0515431325021505310 box21995_1_gram43_run0_eq (box21995_1_gram43_run32_eq)

def box21995_1_gram43 : Tree 12 := .close 35 0xb4a7b7a474534372753242b1749197815471b4514351b251b7415431423191b0b460321074ba97b87385437598b3b75374537153215375327132b351b0515431325021505310
private theorem box21995_1_gram43_checked : box21995_1_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram43_run (by decide +kernel)

def box21995_1_gram41 : Tree 12 := .split 18 0x437574ba9783b7537532738575327385753254b1b46073857532b69073857532b351b051 0 5 (193727762725885) box21995_1_gram42 box21995_1_gram43
private theorem box21995_1_gram41_checked : box21995_1_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram41_run box21995_1_gram41_left_eq box21995_1_gram41_right_eq box21995_1_gram42_checked box21995_1_gram43_checked

private def box21995_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram40_right.bind (run row21995Orientation.signs 31 0x9174975474919781547174ba71949783745371535431b460951074ba97b8738571854375b753753254b191b0b690b46074ba738598b3b7537532b351b051))).map Grid.toRows)
private def box21995_1_gram44_run0 : Option (Grid 12) := box21995_1_gram44_run0Rows.map Grid.ofRows
private theorem box21995_1_gram44_run0_eq : (box21995_1_gram40_right.bind (run row21995Orientation.signs 31 0x9174975474919781547174ba71949783745371535431b460951074ba97b8738571854375b753753254b191b0b690b46074ba738598b3b7537532b351b051)) = box21995_1_gram44_run0 := by decide +kernel

private theorem box21995_1_gram44_run : box21995_1_gram40_right.bind (run row21995Orientation.signs 31 0x9174975474919781547174ba71949783745371535431b460951074ba97b8738571854375b753753254b191b0b690b46074ba738598b3b7537532b351b051) = box21995_1_gram44_run0 :=
  box21995_1_gram44_run0_eq

def box21995_1_gram44 : Tree 12 := .close 31 0x9174975474919781547174ba71949783745371535431b460951074ba97b8738571854375b753753254b191b0b690b46074ba738598b3b7537532b351b051
private theorem box21995_1_gram44_checked : box21995_1_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram44_run (by decide +kernel)

def box21995_1_gram40 : Tree 12 := .split 13 0x32107385215375323210738521537532b4603210215321505310 1 11 (121469120886180) box21995_1_gram41 box21995_1_gram44
private theorem box21995_1_gram40_checked : box21995_1_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram40_run box21995_1_gram40_left_eq box21995_1_gram40_right_eq box21995_1_gram41_checked box21995_1_gram44_checked

def box21995_1_gram38 : Tree 12 := .split 2 0xb690b051 0 5 (182928770499391) box21995_1_gram39 box21995_1_gram40
private theorem box21995_1_gram38_checked : box21995_1_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram38_run box21995_1_gram38_left_eq box21995_1_gram38_right_eq box21995_1_gram39_checked box21995_1_gram40_checked

private def box21995_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram37_right.bind (run row21995Orientation.signs 22 0x4091946040919460409194604091946073857185753240919460a1b973857532409191b07385753254b1b051))).map Grid.toRows)
private def box21995_1_gram45_run0 : Option (Grid 12) := box21995_1_gram45_run0Rows.map Grid.ofRows
private theorem box21995_1_gram45_run0_eq : (box21995_1_gram37_right.bind (run row21995Orientation.signs 22 0x4091946040919460409194604091946073857185753240919460a1b973857532409191b07385753254b1b051)) = box21995_1_gram45_run0 := by decide +kernel

private theorem box21995_1_gram45_run : box21995_1_gram37_right.bind (run row21995Orientation.signs 22 0x4091946040919460409194604091946073857185753240919460a1b973857532409191b07385753254b1b051) = box21995_1_gram45_run0 :=
  box21995_1_gram45_run0_eq

private def box21995_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram45_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box21995_1_gram45_left : Option (Grid 12) := box21995_1_gram45_leftRows.map Grid.ofRows
private theorem box21995_1_gram45_left_eq : splitChild? row21995Orientation.signs box21995_1_gram45_run0 0 0 0 5 (182928770499391) false = box21995_1_gram45_left := by decide +kernel

private def box21995_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram45_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box21995_1_gram45_right : Option (Grid 12) := box21995_1_gram45_rightRows.map Grid.ofRows
private theorem box21995_1_gram45_right_eq : splitChild? row21995Orientation.signs box21995_1_gram45_run0 0 0 0 5 (182928770499391) true = box21995_1_gram45_right := by decide +kernel

private def box21995_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram45_left.bind (run row21995Orientation.signs 28 0x857484727532849174919471547191b074908410321074ba97b87385718598b3b7538253715380537532b351b05180514231b49021505310))).map Grid.toRows)
private def box21995_1_gram46_run0 : Option (Grid 12) := box21995_1_gram46_run0Rows.map Grid.ofRows
private theorem box21995_1_gram46_run0_eq : (box21995_1_gram45_left.bind (run row21995Orientation.signs 28 0x857484727532849174919471547191b074908410321074ba97b87385718598b3b7538253715380537532b351b05180514231b49021505310)) = box21995_1_gram46_run0 := by decide +kernel

private theorem box21995_1_gram46_run : box21995_1_gram45_left.bind (run row21995Orientation.signs 28 0x857484727532849174919471547191b074908410321074ba97b87385718598b3b7538253715380537532b351b05180514231b49021505310) = box21995_1_gram46_run0 :=
  box21995_1_gram46_run0_eq

def box21995_1_gram46 : Tree 12 := .close 28 0x857484727532849174919471547191b074908410321074ba97b87385718598b3b7538253715380537532b351b05180514231b49021505310
private theorem box21995_1_gram46_checked : box21995_1_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram46_run (by decide +kernel)

private def box21995_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram45_right.bind (run row21995Orientation.signs 20 0x40a9a097709440919471974191b0946074ba71baa0b997b898b3b7534091b351b051b49094605310))).map Grid.toRows)
private def box21995_1_gram47_run0 : Option (Grid 12) := box21995_1_gram47_run0Rows.map Grid.ofRows
private theorem box21995_1_gram47_run0_eq : (box21995_1_gram45_right.bind (run row21995Orientation.signs 20 0x40a9a097709440919471974191b0946074ba71baa0b997b898b3b7534091b351b051b49094605310)) = box21995_1_gram47_run0 := by decide +kernel

private theorem box21995_1_gram47_run : box21995_1_gram45_right.bind (run row21995Orientation.signs 20 0x40a9a097709440919471974191b0946074ba71baa0b997b898b3b7534091b351b051b49094605310) = box21995_1_gram47_run0 :=
  box21995_1_gram47_run0_eq

def box21995_1_gram47 : Tree 12 := .close 20 0x40a9a097709440919471974191b0946074ba71baa0b997b898b3b7534091b351b051b49094605310
private theorem box21995_1_gram47_checked : box21995_1_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram47_run (by decide +kernel)

def box21995_1_gram45 : Tree 12 := .split 22 0x4091946040919460409194604091946073857185753240919460a1b973857532409191b07385753254b1b051 0 5 (182928770499391) box21995_1_gram46 box21995_1_gram47
private theorem box21995_1_gram45_checked : box21995_1_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram45_run box21995_1_gram45_left_eq box21995_1_gram45_right_eq box21995_1_gram46_checked box21995_1_gram47_checked

def box21995_1_gram37 : Tree 12 := .split 15 0x321073852153753221303210738521537532213032107385753221535310 1 11 (133334497181351) box21995_1_gram38 box21995_1_gram45
private theorem box21995_1_gram37_checked : box21995_1_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram37_run box21995_1_gram37_left_eq box21995_1_gram37_right_eq box21995_1_gram38_checked box21995_1_gram45_checked

def box21995_1_gram35 : Tree 12 := .split 0 0x0 0 5 (161330786046403) box21995_1_gram36 box21995_1_gram37
private theorem box21995_1_gram35_checked : box21995_1_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram35_run box21995_1_gram35_left_eq box21995_1_gram35_right_eq box21995_1_gram36_checked box21995_1_gram37_checked

private def box21995_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram34_right.bind (run row21995Orientation.signs 13 0xa194947174baa1b971a997b8a1b591b59583b75398b1b451b351))).map Grid.toRows)
private def box21995_1_gram48_run0 : Option (Grid 12) := box21995_1_gram48_run0Rows.map Grid.ofRows
private theorem box21995_1_gram48_run0_eq : (box21995_1_gram34_right.bind (run row21995Orientation.signs 13 0xa194947174baa1b971a997b8a1b591b59583b75398b1b451b351)) = box21995_1_gram48_run0 := by decide +kernel

private theorem box21995_1_gram48_run : box21995_1_gram34_right.bind (run row21995Orientation.signs 13 0xa194947174baa1b971a997b8a1b591b59583b75398b1b451b351) = box21995_1_gram48_run0 :=
  box21995_1_gram48_run0_eq

def box21995_1_gram48 : Tree 12 := .close 13 0xa194947174baa1b971a997b8a1b591b59583b75398b1b451b351
private theorem box21995_1_gram48_checked : box21995_1_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram48_run (by decide +kernel)

def box21995_1_gram34 : Tree 12 := .split 15 0x7185502121303210215321303210215321303210215321303210215398b1 1 11 (157065249771694) box21995_1_gram35 box21995_1_gram48
theorem box21995_1_gram34_checked : box21995_1_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram34_run box21995_1_gram34_left_eq box21995_1_gram34_right_eq box21995_1_gram35_checked box21995_1_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
