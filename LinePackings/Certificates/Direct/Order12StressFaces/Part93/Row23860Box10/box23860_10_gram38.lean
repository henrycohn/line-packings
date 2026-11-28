module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box10.Bounds

/-! # Gram checks for row 23860 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram0_right.bind (run row23860Orientation.signs 15 0x32102153213032102153502121303210215321303210a1b4215321303210))).map Grid.toRows)
private def box23860_10_gram38_run0 : Option (Grid 12) := box23860_10_gram38_run0Rows.map Grid.ofRows
private theorem box23860_10_gram38_run0_eq : (box23860_10_gram0_right.bind (run row23860Orientation.signs 15 0x32102153213032102153502121303210215321303210a1b4215321303210)) = box23860_10_gram38_run0 := by decide +kernel

private theorem box23860_10_gram38_run : box23860_10_gram0_right.bind (run row23860Orientation.signs 15 0x32102153213032102153502121303210215321303210a1b4215321303210) = box23860_10_gram38_run0 :=
  box23860_10_gram38_run0_eq

private def box23860_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram38_run0 0 0 1 11 (159110724029403) false).map Grid.toRows)
private def box23860_10_gram38_left : Option (Grid 12) := box23860_10_gram38_leftRows.map Grid.ofRows
private theorem box23860_10_gram38_left_eq : splitChild? row23860Orientation.signs box23860_10_gram38_run0 0 0 1 11 (159110724029403) false = box23860_10_gram38_left := by decide +kernel

private def box23860_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram38_run0 0 0 1 11 (159110724029403) true).map Grid.toRows)
private def box23860_10_gram38_right : Option (Grid 12) := box23860_10_gram38_rightRows.map Grid.ofRows
private theorem box23860_10_gram38_right_eq : splitChild? row23860Orientation.signs box23860_10_gram38_run0 0 0 1 11 (159110724029403) true = box23860_10_gram38_right := by decide +kernel

private def box23860_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram38_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_10_gram39_run0 : Option (Grid 12) := box23860_10_gram39_run0Rows.map Grid.ofRows
private theorem box23860_10_gram39_run0_eq : (box23860_10_gram38_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_10_gram39_run0 := by decide +kernel

private theorem box23860_10_gram39_run : box23860_10_gram38_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_10_gram39_run0 :=
  box23860_10_gram39_run0_eq

private def box23860_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram39_run0 0 0 0 5 (164625279770771) false).map Grid.toRows)
private def box23860_10_gram39_left : Option (Grid 12) := box23860_10_gram39_leftRows.map Grid.ofRows
private theorem box23860_10_gram39_left_eq : splitChild? row23860Orientation.signs box23860_10_gram39_run0 0 0 0 5 (164625279770771) false = box23860_10_gram39_left := by decide +kernel

private def box23860_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram39_run0 0 0 0 5 (164625279770771) true).map Grid.toRows)
private def box23860_10_gram39_right : Option (Grid 12) := box23860_10_gram39_rightRows.map Grid.ofRows
private theorem box23860_10_gram39_right_eq : splitChild? row23860Orientation.signs box23860_10_gram39_run0 0 0 0 5 (164625279770771) true = box23860_10_gram39_right := by decide +kernel

private def box23860_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram39_left.bind (run row23860Orientation.signs 30 0x74a994a797a497537532956094606540742053104210738570539562605275324051923150215460426091602130321061b573856052215065405310))).map Grid.toRows)
private def box23860_10_gram40_run0 : Option (Grid 12) := box23860_10_gram40_run0Rows.map Grid.ofRows
private theorem box23860_10_gram40_run0_eq : (box23860_10_gram39_left.bind (run row23860Orientation.signs 30 0x74a994a797a497537532956094606540742053104210738570539562605275324051923150215460426091602130321061b573856052215065405310)) = box23860_10_gram40_run0 := by decide +kernel

private theorem box23860_10_gram40_run : box23860_10_gram39_left.bind (run row23860Orientation.signs 30 0x74a994a797a497537532956094606540742053104210738570539562605275324051923150215460426091602130321061b573856052215065405310) = box23860_10_gram40_run0 :=
  box23860_10_gram40_run0_eq

def box23860_10_gram40 : Tree 12 := .close 30 0x74a994a797a497537532956094606540742053104210738570539562605275324051923150215460426091602130321061b573856052215065405310
private theorem box23860_10_gram40_checked : box23860_10_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram40_run (by decide +kernel)

private theorem box23860_10_gram41_run : box23860_10_gram39_right.bind (run row23860Orientation.signs 0 0x0) = box23860_10_gram39_right :=
  run_from_zero row23860Orientation.signs 0 box23860_10_gram39_right

private def box23860_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram39_right 0 0 1 11 (135756195730783) false).map Grid.toRows)
private def box23860_10_gram41_left : Option (Grid 12) := box23860_10_gram41_leftRows.map Grid.ofRows
private theorem box23860_10_gram41_left_eq : splitChild? row23860Orientation.signs box23860_10_gram39_right 0 0 1 11 (135756195730783) false = box23860_10_gram41_left := by decide +kernel

private def box23860_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram39_right 0 0 1 11 (135756195730783) true).map Grid.toRows)
private def box23860_10_gram41_right : Option (Grid 12) := box23860_10_gram41_rightRows.map Grid.ofRows
private theorem box23860_10_gram41_right_eq : splitChild? row23860Orientation.signs box23860_10_gram39_right 0 0 1 11 (135756195730783) true = box23860_10_gram41_right := by decide +kernel

private def box23860_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram41_left.bind (run row23860Orientation.signs 4 0x61b54051654054b1))).map Grid.toRows)
private def box23860_10_gram42_run0 : Option (Grid 12) := box23860_10_gram42_run0Rows.map Grid.ofRows
private theorem box23860_10_gram42_run0_eq : (box23860_10_gram41_left.bind (run row23860Orientation.signs 4 0x61b54051654054b1)) = box23860_10_gram42_run0 := by decide +kernel

private theorem box23860_10_gram42_run : box23860_10_gram41_left.bind (run row23860Orientation.signs 4 0x61b54051654054b1) = box23860_10_gram42_run0 :=
  box23860_10_gram42_run0_eq

private def box23860_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram42_run0 0 0 0 5 (185222530198707) false).map Grid.toRows)
private def box23860_10_gram42_left : Option (Grid 12) := box23860_10_gram42_leftRows.map Grid.ofRows
private theorem box23860_10_gram42_left_eq : splitChild? row23860Orientation.signs box23860_10_gram42_run0 0 0 0 5 (185222530198707) false = box23860_10_gram42_left := by decide +kernel

private def box23860_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram42_run0 0 0 0 5 (185222530198707) true).map Grid.toRows)
private def box23860_10_gram42_right : Option (Grid 12) := box23860_10_gram42_rightRows.map Grid.ofRows
private theorem box23860_10_gram42_right_eq : splitChild? row23860Orientation.signs box23860_10_gram42_run0 0 0 0 5 (185222530198707) true = box23860_10_gram42_right := by decide +kernel

private def box23860_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram42_left.bind (run row23860Orientation.signs 23 0x213032107385215360527532426065402130321073852153605275322130712032107385b0514051215065405310))).map Grid.toRows)
private def box23860_10_gram43_run0 : Option (Grid 12) := box23860_10_gram43_run0Rows.map Grid.ofRows
private theorem box23860_10_gram43_run0_eq : (box23860_10_gram42_left.bind (run row23860Orientation.signs 23 0x213032107385215360527532426065402130321073852153605275322130712032107385b0514051215065405310)) = box23860_10_gram43_run0 := by decide +kernel

private theorem box23860_10_gram43_run : box23860_10_gram42_left.bind (run row23860Orientation.signs 23 0x213032107385215360527532426065402130321073852153605275322130712032107385b0514051215065405310) = box23860_10_gram43_run0 :=
  box23860_10_gram43_run0_eq

private def box23860_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram43_run0 0 0 1 11 (124078931581473) false).map Grid.toRows)
private def box23860_10_gram43_left : Option (Grid 12) := box23860_10_gram43_leftRows.map Grid.ofRows
private theorem box23860_10_gram43_left_eq : splitChild? row23860Orientation.signs box23860_10_gram43_run0 0 0 1 11 (124078931581473) false = box23860_10_gram43_left := by decide +kernel

private def box23860_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram43_run0 0 0 1 11 (124078931581473) true).map Grid.toRows)
private def box23860_10_gram43_right : Option (Grid 12) := box23860_10_gram43_rightRows.map Grid.ofRows
private theorem box23860_10_gram43_right_eq : splitChild? row23860Orientation.signs box23860_10_gram43_run0 0 0 1 11 (124078931581473) true = box23860_10_gram43_right := by decide +kernel

private def box23860_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram43_left.bind (run row23860Orientation.signs 32 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261b06164b021b094609540654074206310321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b57385753286b154b1b0513210))).map Grid.toRows)
private def box23860_10_gram44_run0 : Option (Grid 12) := box23860_10_gram44_run0Rows.map Grid.ofRows
private theorem box23860_10_gram44_run0_eq : (box23860_10_gram43_left.bind (run row23860Orientation.signs 32 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261b06164b021b094609540654074206310321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b57385753286b154b1b0513210)) = box23860_10_gram44_run0 := by decide +kernel

private def box23860_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram44_run0.bind (run row23860Orientation.signs 22 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261))).map Grid.toRows)
private def box23860_10_gram44_run32 : Option (Grid 12) := box23860_10_gram44_run32Rows.map Grid.ofRows
private theorem box23860_10_gram44_run32_eq : (box23860_10_gram44_run0.bind (run row23860Orientation.signs 22 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261)) = box23860_10_gram44_run32 := by decide +kernel

private theorem box23860_10_gram44_run : box23860_10_gram43_left.bind (run row23860Orientation.signs 54 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261b06164b021b094609540654074206310321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b57385753286b154b1b0513210) = box23860_10_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261b06164b021b094609540654074206310321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b57385753286b154b1b0513210 box23860_10_gram44_run0_eq (box23860_10_gram44_run32_eq)

def box23860_10_gram44 : Tree 12 := .close 54 0x7396738597a4765476424251762164b061b021b09460426074a994a721b597a497537153605275327132b261b06164b021b094609540654074206310321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b57385753286b154b1b0513210
private theorem box23860_10_gram44_checked : box23860_10_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram44_run (by decide +kernel)

private def box23860_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram43_right.bind (run row23860Orientation.signs 25 0x74a994a797a497539562743242515341432194b092b021b0b9609540b210321021b573859562753254b1b261b061b05161b0))).map Grid.toRows)
private def box23860_10_gram45_run0 : Option (Grid 12) := box23860_10_gram45_run0Rows.map Grid.ofRows
private theorem box23860_10_gram45_run0_eq : (box23860_10_gram43_right.bind (run row23860Orientation.signs 25 0x74a994a797a497539562743242515341432194b092b021b0b9609540b210321021b573859562753254b1b261b061b05161b0)) = box23860_10_gram45_run0 := by decide +kernel

private theorem box23860_10_gram45_run : box23860_10_gram43_right.bind (run row23860Orientation.signs 25 0x74a994a797a497539562743242515341432194b092b021b0b9609540b210321021b573859562753254b1b261b061b05161b0) = box23860_10_gram45_run0 :=
  box23860_10_gram45_run0_eq

def box23860_10_gram45 : Tree 12 := .close 25 0x74a994a797a497539562743242515341432194b092b021b0b9609540b210321021b573859562753254b1b261b061b05161b0
private theorem box23860_10_gram45_checked : box23860_10_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram45_run (by decide +kernel)

def box23860_10_gram43 : Tree 12 := .split 23 0x213032107385215360527532426065402130321073852153605275322130712032107385b0514051215065405310 1 11 (124078931581473) box23860_10_gram44 box23860_10_gram45
private theorem box23860_10_gram43_checked : box23860_10_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram43_run box23860_10_gram43_left_eq box23860_10_gram43_right_eq box23860_10_gram44_checked box23860_10_gram45_checked

private def box23860_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram42_right.bind (run row23860Orientation.signs 8 0x32102153321021533210738521505310))).map Grid.toRows)
private def box23860_10_gram46_run0 : Option (Grid 12) := box23860_10_gram46_run0Rows.map Grid.ofRows
private theorem box23860_10_gram46_run0_eq : (box23860_10_gram42_right.bind (run row23860Orientation.signs 8 0x32102153321021533210738521505310)) = box23860_10_gram46_run0 := by decide +kernel

private theorem box23860_10_gram46_run : box23860_10_gram42_right.bind (run row23860Orientation.signs 8 0x32102153321021533210738521505310) = box23860_10_gram46_run0 :=
  box23860_10_gram46_run0_eq

private def box23860_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram46_run0 0 0 1 11 (124078931581473) false).map Grid.toRows)
private def box23860_10_gram46_left : Option (Grid 12) := box23860_10_gram46_leftRows.map Grid.ofRows
private theorem box23860_10_gram46_left_eq : splitChild? row23860Orientation.signs box23860_10_gram46_run0 0 0 1 11 (124078931581473) false = box23860_10_gram46_left := by decide +kernel

private def box23860_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram46_run0 0 0 1 11 (124078931581473) true).map Grid.toRows)
private def box23860_10_gram46_right : Option (Grid 12) := box23860_10_gram46_rightRows.map Grid.ofRows
private theorem box23860_10_gram46_right_eq : splitChild? row23860Orientation.signs box23860_10_gram46_run0 0 0 1 11 (124078931581473) true = box23860_10_gram46_right := by decide +kernel

private def box23860_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram46_left.bind (run row23860Orientation.signs 13 0xa243a394ba64a04194b064b0425343514051a541b96054b1b051))).map Grid.toRows)
private def box23860_10_gram47_run0 : Option (Grid 12) := box23860_10_gram47_run0Rows.map Grid.ofRows
private theorem box23860_10_gram47_run0_eq : (box23860_10_gram46_left.bind (run row23860Orientation.signs 13 0xa243a394ba64a04194b064b0425343514051a541b96054b1b051)) = box23860_10_gram47_run0 := by decide +kernel

private theorem box23860_10_gram47_run : box23860_10_gram46_left.bind (run row23860Orientation.signs 13 0xa243a394ba64a04194b064b0425343514051a541b96054b1b051) = box23860_10_gram47_run0 :=
  box23860_10_gram47_run0_eq

private def box23860_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram47_run0 0 0 0 5 (195521155412675) false).map Grid.toRows)
private def box23860_10_gram47_left : Option (Grid 12) := box23860_10_gram47_leftRows.map Grid.ofRows
private theorem box23860_10_gram47_left_eq : splitChild? row23860Orientation.signs box23860_10_gram47_run0 0 0 0 5 (195521155412675) false = box23860_10_gram47_left := by decide +kernel

private def box23860_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram47_run0 0 0 0 5 (195521155412675) true).map Grid.toRows)
private def box23860_10_gram47_right : Option (Grid 12) := box23860_10_gram47_rightRows.map Grid.ofRows
private theorem box23860_10_gram47_right_eq : splitChild? row23860Orientation.signs box23860_10_gram47_run0 0 0 0 5 (195521155412675) true = box23860_10_gram47_right := by decide +kernel

private def box23860_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram47_left.bind (run row23860Orientation.signs 32 0x327573a475a374a3a543a5327420a3b97385a375a39442537053a543753294b0b9604260ba4032107385a394a072605275327032b3514351b0514051325021505310))).map Grid.toRows)
private def box23860_10_gram48_run0 : Option (Grid 12) := box23860_10_gram48_run0Rows.map Grid.ofRows
private theorem box23860_10_gram48_run0_eq : (box23860_10_gram47_left.bind (run row23860Orientation.signs 32 0x327573a475a374a3a543a5327420a3b97385a375a39442537053a543753294b0b9604260ba4032107385a394a072605275327032b3514351b0514051325021505310)) = box23860_10_gram48_run0 := by decide +kernel

private def box23860_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram48_run0.bind (run row23860Orientation.signs 1 0x3275))).map Grid.toRows)
private def box23860_10_gram48_run32 : Option (Grid 12) := box23860_10_gram48_run32Rows.map Grid.ofRows
private theorem box23860_10_gram48_run32_eq : (box23860_10_gram48_run0.bind (run row23860Orientation.signs 1 0x3275)) = box23860_10_gram48_run32 := by decide +kernel

private theorem box23860_10_gram48_run : box23860_10_gram47_left.bind (run row23860Orientation.signs 33 0x327573a475a374a3a543a5327420a3b97385a375a39442537053a543753294b0b9604260ba4032107385a394a072605275327032b3514351b0514051325021505310) = box23860_10_gram48_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x327573a475a374a3a543a5327420a3b97385a375a39442537053a543753294b0b9604260ba4032107385a394a072605275327032b3514351b0514051325021505310 box23860_10_gram48_run0_eq (box23860_10_gram48_run32_eq)

def box23860_10_gram48 : Tree 12 := .close 33 0x327573a475a374a3a543a5327420a3b97385a375a39442537053a543753294b0b9604260ba4032107385a394a072605275327032b3514351b0514051325021505310
private theorem box23860_10_gram48_checked : box23860_10_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram48_run (by decide +kernel)

private def box23860_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram47_right.bind (run row23860Orientation.signs 17 0x43a9a375a543a532a3b9a39494b0b960ba40a543a243a0727032b3514351b0515310))).map Grid.toRows)
private def box23860_10_gram49_run0 : Option (Grid 12) := box23860_10_gram49_run0Rows.map Grid.ofRows
private theorem box23860_10_gram49_run0_eq : (box23860_10_gram47_right.bind (run row23860Orientation.signs 17 0x43a9a375a543a532a3b9a39494b0b960ba40a543a243a0727032b3514351b0515310)) = box23860_10_gram49_run0 := by decide +kernel

private theorem box23860_10_gram49_run : box23860_10_gram47_right.bind (run row23860Orientation.signs 17 0x43a9a375a543a532a3b9a39494b0b960ba40a543a243a0727032b3514351b0515310) = box23860_10_gram49_run0 :=
  box23860_10_gram49_run0_eq

def box23860_10_gram49 : Tree 12 := .close 17 0x43a9a375a543a532a3b9a39494b0b960ba40a543a243a0727032b3514351b0515310
private theorem box23860_10_gram49_checked : box23860_10_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram49_run (by decide +kernel)

def box23860_10_gram47 : Tree 12 := .split 13 0xa243a394ba64a04194b064b0425343514051a541b96054b1b051 0 5 (195521155412675) box23860_10_gram48 box23860_10_gram49
private theorem box23860_10_gram47_checked : box23860_10_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram47_run box23860_10_gram47_left_eq box23860_10_gram47_right_eq box23860_10_gram48_checked box23860_10_gram49_checked

private def box23860_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram46_right.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394ba6442532153a2436052b261a04194b06540321021b5a394425321536052b2614351405194b064b0b9606540321061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_10_gram50_run0 : Option (Grid 12) := box23860_10_gram50_run0Rows.map Grid.ofRows
private theorem box23860_10_gram50_run0_eq : (box23860_10_gram46_right.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394ba6442532153a2436052b261a04194b06540321021b5a394425321536052b2614351405194b064b0b9606540321061b521b5a1b4b25354b1b261b351b251b051)) = box23860_10_gram50_run0 := by decide +kernel

private def box23860_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram50_run0.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394))).map Grid.toRows)
private def box23860_10_gram50_run32 : Option (Grid 12) := box23860_10_gram50_run32Rows.map Grid.ofRows
private theorem box23860_10_gram50_run32_eq : (box23860_10_gram50_run0.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394)) = box23860_10_gram50_run32 := by decide +kernel

private def box23860_10_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram50_run32.bind (run row23860Orientation.signs 4 0x63a9a375a5436352))).map Grid.toRows)
private def box23860_10_gram50_run64 : Option (Grid 12) := box23860_10_gram50_run64Rows.map Grid.ofRows
private theorem box23860_10_gram50_run64_eq : (box23860_10_gram50_run32.bind (run row23860Orientation.signs 4 0x63a9a375a5436352)) = box23860_10_gram50_run64 := by decide +kernel

private theorem box23860_10_gram50_run : box23860_10_gram46_right.bind (run row23860Orientation.signs 68 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394ba6442532153a2436052b261a04194b06540321021b5a394425321536052b2614351405194b064b0b9606540321061b521b5a1b4b25354b1b261b351b251b051) = box23860_10_gram50_run64 :=
  run_from_eq row23860Orientation.signs 32 36 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394ba6442532153a2436052b261a04194b06540321021b5a394425321536052b2614351405194b064b0b9606540321061b521b5a1b4b25354b1b261b351b251b051 box23860_10_gram50_run0_eq (run_from_eq row23860Orientation.signs 32 4 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394 box23860_10_gram50_run32_eq (box23860_10_gram50_run64_eq))

def box23860_10_gram50 : Tree 12 := .close 68 0x63a9a375a5436352a532a2b0a640a3b9a0b9ba40a072a2b97032a2b192b0ba40321021b5a1b42153a0727032b261ba40321021b52153a543a243a0727032b2614260321021b5a394ba6442532153a2436052b261a04194b06540321021b5a394425321536052b2614351405194b064b0b9606540321061b521b5a1b4b25354b1b261b351b251b051
private theorem box23860_10_gram50_checked : box23860_10_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram50_run (by decide +kernel)

def box23860_10_gram46 : Tree 12 := .split 8 0x32102153321021533210738521505310 1 11 (124078931581473) box23860_10_gram47 box23860_10_gram50
private theorem box23860_10_gram46_checked : box23860_10_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram46_run box23860_10_gram46_left_eq box23860_10_gram46_right_eq box23860_10_gram47_checked box23860_10_gram50_checked

def box23860_10_gram42 : Tree 12 := .split 4 0x61b54051654054b1 0 5 (185222530198707) box23860_10_gram43 box23860_10_gram46
private theorem box23860_10_gram42_checked : box23860_10_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram42_run box23860_10_gram42_left_eq box23860_10_gram42_right_eq box23860_10_gram43_checked box23860_10_gram46_checked

private def box23860_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram41_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251))).map Grid.toRows)
private def box23860_10_gram51_run0 : Option (Grid 12) := box23860_10_gram51_run0Rows.map Grid.ofRows
private theorem box23860_10_gram51_run0_eq : (box23860_10_gram41_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251)) = box23860_10_gram51_run0 := by decide +kernel

private theorem box23860_10_gram51_run : box23860_10_gram41_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251) = box23860_10_gram51_run0 :=
  box23860_10_gram51_run0_eq

private def box23860_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram51_run0 0 0 0 5 (185222530198707) false).map Grid.toRows)
private def box23860_10_gram51_left : Option (Grid 12) := box23860_10_gram51_leftRows.map Grid.ofRows
private theorem box23860_10_gram51_left_eq : splitChild? row23860Orientation.signs box23860_10_gram51_run0 0 0 0 5 (185222530198707) false = box23860_10_gram51_left := by decide +kernel

private def box23860_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram51_run0 0 0 0 5 (185222530198707) true).map Grid.toRows)
private def box23860_10_gram51_right : Option (Grid 12) := box23860_10_gram51_rightRows.map Grid.ofRows
private theorem box23860_10_gram51_right_eq : splitChild? row23860Orientation.signs box23860_10_gram51_run0 0 0 0 5 (185222530198707) true = box23860_10_gram51_right := by decide +kernel

private def box23860_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram51_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_10_gram52_run0 : Option (Grid 12) := box23860_10_gram52_run0Rows.map Grid.ofRows
private theorem box23860_10_gram52_run0_eq : (box23860_10_gram51_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_10_gram52_run0 := by decide +kernel

private theorem box23860_10_gram52_run : box23860_10_gram51_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_10_gram52_run0 :=
  box23860_10_gram52_run0_eq

def box23860_10_gram52 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_10_gram52_checked : box23860_10_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram52_run (by decide +kernel)

private def box23860_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram51_right.bind (run row23860Orientation.signs 32 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b26143214260321021b5b25342532153b3526052b26143214260321061b521b5215365b2b261321061b521b5215365b2b261a04132107385b2532153b351405153103210))).map Grid.toRows)
private def box23860_10_gram53_run0 : Option (Grid 12) := box23860_10_gram53_run0Rows.map Grid.ofRows
private theorem box23860_10_gram53_run0_eq : (box23860_10_gram51_right.bind (run row23860Orientation.signs 32 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b26143214260321021b5b25342532153b3526052b26143214260321061b521b5215365b2b261321061b521b5215365b2b261a04132107385b2532153b351405153103210)) = box23860_10_gram53_run0 := by decide +kernel

private def box23860_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram53_run0.bind (run row23860Orientation.signs 19 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b2614321))).map Grid.toRows)
private def box23860_10_gram53_run32 : Option (Grid 12) := box23860_10_gram53_run32Rows.map Grid.ofRows
private theorem box23860_10_gram53_run32_eq : (box23860_10_gram53_run0.bind (run row23860Orientation.signs 19 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b2614321)) = box23860_10_gram53_run32 := by decide +kernel

private theorem box23860_10_gram53_run : box23860_10_gram51_right.bind (run row23860Orientation.signs 51 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b26143214260321021b5b25342532153b3526052b26143214260321061b521b5215365b2b261321061b521b5215365b2b261a04132107385b2532153b351405153103210) = box23860_10_gram53_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b26143214260321021b5b25342532153b3526052b26143214260321061b521b5215365b2b261321061b521b5215365b2b261a04132107385b2532153b351405153103210 box23860_10_gram53_run0_eq (box23860_10_gram53_run32_eq)

private def box23860_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram53_run32 0 0 1 11 (147433459880093) false).map Grid.toRows)
private def box23860_10_gram53_left : Option (Grid 12) := box23860_10_gram53_leftRows.map Grid.ofRows
private theorem box23860_10_gram53_left_eq : splitChild? row23860Orientation.signs box23860_10_gram53_run32 0 0 1 11 (147433459880093) false = box23860_10_gram53_left := by decide +kernel

private def box23860_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_10_gram53_run32 0 0 1 11 (147433459880093) true).map Grid.toRows)
private def box23860_10_gram53_right : Option (Grid 12) := box23860_10_gram53_rightRows.map Grid.ofRows
private theorem box23860_10_gram53_right_eq : splitChild? row23860Orientation.signs box23860_10_gram53_run32 0 0 1 11 (147433459880093) true = box23860_10_gram53_right := by decide +kernel

private def box23860_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram53_left.bind (run row23860Orientation.signs 32 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453b2532153a072b3526052b73271327032b2614351405164b0b960b720321061b521b571b47453b2532153a24365b2a37254b142b1b261b351b051432142603210))).map Grid.toRows)
private def box23860_10_gram54_run0 : Option (Grid 12) := box23860_10_gram54_run0Rows.map Grid.ofRows
private theorem box23860_10_gram54_run0_eq : (box23860_10_gram53_left.bind (run row23860Orientation.signs 32 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453b2532153a072b3526052b73271327032b2614351405164b0b960b720321061b521b571b47453b2532153a24365b2a37254b142b1b261b351b051432142603210)) = box23860_10_gram54_run0 := by decide +kernel

private def box23860_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram54_run0.bind (run row23860Orientation.signs 28 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453))).map Grid.toRows)
private def box23860_10_gram54_run32 : Option (Grid 12) := box23860_10_gram54_run32Rows.map Grid.ofRows
private theorem box23860_10_gram54_run32_eq : (box23860_10_gram54_run0.bind (run row23860Orientation.signs 28 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453)) = box23860_10_gram54_run32 := by decide +kernel

private theorem box23860_10_gram54_run : box23860_10_gram53_left.bind (run row23860Orientation.signs 60 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453b2532153a072b3526052b73271327032b2614351405164b0b960b720321061b521b571b47453b2532153a24365b2a37254b142b1b261b351b051432142603210) = box23860_10_gram54_run32 :=
  run_from_eq row23860Orientation.signs 32 28 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453b2532153a072b3526052b73271327032b2614351405164b0b960b720321061b521b571b47453b2532153a24365b2a37254b142b1b261b351b051432142603210 box23860_10_gram54_run0_eq (box23860_10_gram54_run32_eq)

def box23860_10_gram54 : Tree 12 := .close 60 0x94a09430a0b943a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b061b021b04260ba40321021b571b4ba647453b2532153a072b3526052b73271327032b2614351405164b0b960b720321061b521b571b47453b2532153a24365b2a37254b142b1b261b351b051432142603210
private theorem box23860_10_gram54_checked : box23860_10_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_10_gram54_run (by decide +kernel)

private def box23860_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram53_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_10_gram55_run0 : Option (Grid 12) := box23860_10_gram55_run0Rows.map Grid.ofRows
private theorem box23860_10_gram55_run0_eq : (box23860_10_gram53_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_10_gram55_run0 := by decide +kernel

private theorem box23860_10_gram55_run : box23860_10_gram53_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_10_gram55_run0 :=
  box23860_10_gram55_run0_eq

def box23860_10_gram55 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_10_gram55_checked : box23860_10_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram55_run (by decide +kernel)

def box23860_10_gram53 : Tree 12 := .split 51 0x21b5b2532153a243a372b3526052b2614321321061b521b542532153a24365b2a372b26143214260321021b5b25342532153b3526052b26143214260321061b521b5215365b2b261321061b521b5215365b2b261a04132107385b2532153b351405153103210 1 11 (147433459880093) box23860_10_gram54 box23860_10_gram55
private theorem box23860_10_gram53_checked : box23860_10_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram53_run box23860_10_gram53_left_eq box23860_10_gram53_right_eq box23860_10_gram54_checked box23860_10_gram55_checked

def box23860_10_gram51 : Tree 12 := .split 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251 0 5 (185222530198707) box23860_10_gram52 box23860_10_gram53
private theorem box23860_10_gram51_checked : box23860_10_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram51_run box23860_10_gram51_left_eq box23860_10_gram51_right_eq box23860_10_gram52_checked box23860_10_gram53_checked

def box23860_10_gram41 : Tree 12 := .split 0 0x0 1 11 (135756195730783) box23860_10_gram42 box23860_10_gram51
private theorem box23860_10_gram41_checked : box23860_10_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram41_run box23860_10_gram41_left_eq box23860_10_gram41_right_eq box23860_10_gram42_checked box23860_10_gram51_checked

def box23860_10_gram39 : Tree 12 := .split 1 0x54b1 0 5 (164625279770771) box23860_10_gram40 box23860_10_gram41
private theorem box23860_10_gram39_checked : box23860_10_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box23860_10_gram39_run box23860_10_gram39_left_eq box23860_10_gram39_right_eq box23860_10_gram40_checked box23860_10_gram41_checked

private def box23860_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_10_gram38_right.bind (run row23860Orientation.signs 31 0xb152b261b25121b0b120612061b521b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_10_gram56_run0 : Option (Grid 12) := box23860_10_gram56_run0Rows.map Grid.ofRows
private theorem box23860_10_gram56_run0_eq : (box23860_10_gram38_right.bind (run row23860Orientation.signs 31 0xb152b261b25121b0b120612061b521b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_10_gram56_run0 := by decide +kernel

private theorem box23860_10_gram56_run : box23860_10_gram38_right.bind (run row23860Orientation.signs 31 0xb152b261b25121b0b120612061b521b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_10_gram56_run0 :=
  box23860_10_gram56_run0_eq

def box23860_10_gram56 : Tree 12 := .close 31 0xb152b261b25121b0b120612061b521b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_10_gram56_checked : box23860_10_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box23860_10_gram56_run (by decide +kernel)

def box23860_10_gram38 : Tree 12 := .split 15 0x32102153213032102153502121303210215321303210a1b4215321303210 1 11 (159110724029403) box23860_10_gram39 box23860_10_gram56
theorem box23860_10_gram38_checked : box23860_10_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_10_gram38_run box23860_10_gram38_left_eq box23860_10_gram38_right_eq box23860_10_gram39_checked box23860_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
