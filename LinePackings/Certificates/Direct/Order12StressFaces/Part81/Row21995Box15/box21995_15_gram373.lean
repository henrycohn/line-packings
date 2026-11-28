module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram357_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_15_gram373_run0 : Option (Grid 12) := box21995_15_gram373_run0Rows.map Grid.ofRows
private theorem box21995_15_gram373_run0_eq : (box21995_15_gram357_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_15_gram373_run0 := by decide +kernel

private theorem box21995_15_gram373_run : box21995_15_gram357_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_15_gram373_run0 :=
  box21995_15_gram373_run0_eq

private def box21995_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram373_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box21995_15_gram373_left : Option (Grid 12) := box21995_15_gram373_leftRows.map Grid.ofRows
private theorem box21995_15_gram373_left_eq : splitChild? row21995Orientation.signs box21995_15_gram373_run0 0 0 0 5 (182839308731581) false = box21995_15_gram373_left := by decide +kernel

private def box21995_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram373_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box21995_15_gram373_right : Option (Grid 12) := box21995_15_gram373_rightRows.map Grid.ofRows
private theorem box21995_15_gram373_right_eq : splitChild? row21995Orientation.signs box21995_15_gram373_run0 0 0 0 5 (182839308731581) true = box21995_15_gram373_right := by decide +kernel

private def box21995_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram373_left.bind (run row21995Orientation.signs 15 0x7052753271327032b690712032107385908380537032b051325021505310))).map Grid.toRows)
private def box21995_15_gram374_run0 : Option (Grid 12) := box21995_15_gram374_run0Rows.map Grid.ofRows
private theorem box21995_15_gram374_run0_eq : (box21995_15_gram373_left.bind (run row21995Orientation.signs 15 0x7052753271327032b690712032107385908380537032b051325021505310)) = box21995_15_gram374_run0 := by decide +kernel

private theorem box21995_15_gram374_run : box21995_15_gram373_left.bind (run row21995Orientation.signs 15 0x7052753271327032b690712032107385908380537032b051325021505310) = box21995_15_gram374_run0 :=
  box21995_15_gram374_run0_eq

private def box21995_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram374_run0 0 0 1 11 (131369348392753) false).map Grid.toRows)
private def box21995_15_gram374_left : Option (Grid 12) := box21995_15_gram374_leftRows.map Grid.ofRows
private theorem box21995_15_gram374_left_eq : splitChild? row21995Orientation.signs box21995_15_gram374_run0 0 0 1 11 (131369348392753) false = box21995_15_gram374_left := by decide +kernel

private def box21995_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram374_run0 0 0 1 11 (131369348392753) true).map Grid.toRows)
private def box21995_15_gram374_right : Option (Grid 12) := box21995_15_gram374_rightRows.map Grid.ofRows
private theorem box21995_15_gram374_right_eq : splitChild? row21995Orientation.signs box21995_15_gram374_run0 0 0 1 11 (131369348392753) true = box21995_15_gram374_right := by decide +kernel

private def box21995_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram374_left.bind (run row21995Orientation.signs 7 0xb69060b2b69060b290b1b251b051))).map Grid.toRows)
private def box21995_15_gram375_run0 : Option (Grid 12) := box21995_15_gram375_run0Rows.map Grid.ofRows
private theorem box21995_15_gram375_run0_eq : (box21995_15_gram374_left.bind (run row21995Orientation.signs 7 0xb69060b2b69060b290b1b251b051)) = box21995_15_gram375_run0 := by decide +kernel

private theorem box21995_15_gram375_run : box21995_15_gram374_left.bind (run row21995Orientation.signs 7 0xb69060b2b69060b290b1b251b051) = box21995_15_gram375_run0 :=
  box21995_15_gram375_run0_eq

private def box21995_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram375_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram375_left : Option (Grid 12) := box21995_15_gram375_leftRows.map Grid.ofRows
private theorem box21995_15_gram375_left_eq : splitChild? row21995Orientation.signs box21995_15_gram375_run0 0 0 0 5 (180153353839795) false = box21995_15_gram375_left := by decide +kernel

private def box21995_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram375_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram375_right : Option (Grid 12) := box21995_15_gram375_rightRows.map Grid.ofRows
private theorem box21995_15_gram375_right_eq : splitChild? row21995Orientation.signs box21995_15_gram375_run0 0 0 0 5 (180153353839795) true = box21995_15_gram375_right := by decide +kernel

private def box21995_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram375_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba97b8a09760b27052b7327532713240919781732191b061b0b690b4609460b7207120321097b8a06498b39083805360b2b73290b1b351b251b051732121505310))).map Grid.toRows)
private def box21995_15_gram376_run0 : Option (Grid 12) := box21995_15_gram376_run0Rows.map Grid.ofRows
private theorem box21995_15_gram376_run0_eq : (box21995_15_gram375_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba97b8a09760b27052b7327532713240919781732191b061b0b690b4609460b7207120321097b8a06498b39083805360b2b73290b1b351b251b051732121505310)) = box21995_15_gram376_run0 := by decide +kernel

private def box21995_15_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram376_run0.bind (run row21995Orientation.signs 21 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba))).map Grid.toRows)
private def box21995_15_gram376_run32 : Option (Grid 12) := box21995_15_gram376_run32Rows.map Grid.ofRows
private theorem box21995_15_gram376_run32_eq : (box21995_15_gram376_run0.bind (run row21995Orientation.signs 21 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba)) = box21995_15_gram376_run32 := by decide +kernel

private theorem box21995_15_gram376_run : box21995_15_gram375_left.bind (run row21995Orientation.signs 53 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba97b8a09760b27052b7327532713240919781732191b061b0b690b4609460b7207120321097b8a06498b39083805360b2b73290b1b351b251b051732121505310) = box21995_15_gram376_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba97b8a09760b27052b7327532713240919781732191b061b0b690b4609460b7207120321097b8a06498b39083805360b2b73290b1b351b251b051732121505310 box21995_15_gram376_run0_eq (box21995_15_gram376_run32_eq)

def box21995_15_gram376 : Tree 12 := .close 53 0x9741946074ba71ba97b8b7a4a16461b260b2b762764242b1769174914091a6b0b4a0b690b460946074ba97b8a09760b27052b7327532713240919781732191b061b0b690b4609460b7207120321097b8a06498b39083805360b2b73290b1b351b251b051732121505310
private theorem box21995_15_gram376_checked : box21995_15_gram376.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram375_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram376_run (by decide +kernel)

private def box21995_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram375_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781a6b0b4a0b690b4609460b72074baa097a06460b27052753271324091978191b0b690b4609460b72071203210738598b39083805360b2b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram377_run0 : Option (Grid 12) := box21995_15_gram377_run0Rows.map Grid.ofRows
private theorem box21995_15_gram377_run0_eq : (box21995_15_gram375_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781a6b0b4a0b690b4609460b72074baa097a06460b27052753271324091978191b0b690b4609460b72071203210738598b39083805360b2b351b251b05121505310)) = box21995_15_gram377_run0 := by decide +kernel

private def box21995_15_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram377_run0.bind (run row21995Orientation.signs 12 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781))).map Grid.toRows)
private def box21995_15_gram377_run32 : Option (Grid 12) := box21995_15_gram377_run32Rows.map Grid.ofRows
private theorem box21995_15_gram377_run32_eq : (box21995_15_gram377_run0.bind (run row21995Orientation.signs 12 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781)) = box21995_15_gram377_run32 := by decide +kernel

private theorem box21995_15_gram377_run : box21995_15_gram375_right.bind (run row21995Orientation.signs 44 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781a6b0b4a0b690b4609460b72074baa097a06460b27052753271324091978191b0b690b4609460b72071203210738598b39083805360b2b351b251b05121505310) = box21995_15_gram377_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781a6b0b4a0b690b4609460b72074baa097a06460b27052753271324091978191b0b690b4609460b72071203210738598b39083805360b2b351b251b05121505310 box21995_15_gram377_run0_eq (box21995_15_gram377_run32_eq)

def box21995_15_gram377 : Tree 12 := .close 44 0x9741946074ba71ba97b8b7a4a16461b260b2749140919781a6b0b4a0b690b4609460b72074baa097a06460b27052753271324091978191b0b690b4609460b72071203210738598b39083805360b2b351b251b05121505310
private theorem box21995_15_gram377_checked : box21995_15_gram377.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram375_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram377_run (by decide +kernel)

def box21995_15_gram375 : Tree 12 := .split 7 0xb69060b2b69060b290b1b251b051 0 5 (180153353839795) box21995_15_gram376 box21995_15_gram377
private theorem box21995_15_gram375_checked : box21995_15_gram375.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram375_run box21995_15_gram375_left_eq box21995_15_gram375_right_eq box21995_15_gram376_checked box21995_15_gram377_checked

private def box21995_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram374_right.bind (run row21995Orientation.signs 32 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9a197a097a06498b3b25360b29781a6b061b0b690b460b72081b9b398a09798b3b25360b2a091978191b0b6908130b39898b38093b25360b290b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram378_run0 : Option (Grid 12) := box21995_15_gram378_run0Rows.map Grid.ofRows
private theorem box21995_15_gram378_run0_eq : (box21995_15_gram374_right.bind (run row21995Orientation.signs 32 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9a197a097a06498b3b25360b29781a6b061b0b690b460b72081b9b398a09798b3b25360b2a091978191b0b6908130b39898b38093b25360b290b1b351b251b051)) = box21995_15_gram378_run0 := by decide +kernel

private def box21995_15_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram378_run0.bind (run row21995Orientation.signs 32 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9))).map Grid.toRows)
private def box21995_15_gram378_run32 : Option (Grid 12) := box21995_15_gram378_run32Rows.map Grid.ofRows
private theorem box21995_15_gram378_run32_eq : (box21995_15_gram378_run0.bind (run row21995Orientation.signs 32 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9)) = box21995_15_gram378_run32 := by decide +kernel

private def box21995_15_gram378_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram378_run32.bind (run row21995Orientation.signs 19 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b762764276917491))).map Grid.toRows)
private def box21995_15_gram378_run64 : Option (Grid 12) := box21995_15_gram378_run64Rows.map Grid.ofRows
private theorem box21995_15_gram378_run64_eq : (box21995_15_gram378_run32.bind (run row21995Orientation.signs 19 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b762764276917491)) = box21995_15_gram378_run64 := by decide +kernel

private theorem box21995_15_gram378_run : box21995_15_gram374_right.bind (run row21995Orientation.signs 83 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9a197a097a06498b3b25360b29781a6b061b0b690b460b72081b9b398a09798b3b25360b2a091978191b0b6908130b39898b38093b25360b290b1b351b251b051) = box21995_15_gram378_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9a197a097a06498b3b25360b29781a6b061b0b690b460b72081b9b398a09798b3b25360b2a091978191b0b6908130b39898b38093b25360b290b1b351b251b051 box21995_15_gram378_run0_eq (run_from_eq row21995Orientation.signs 32 19 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9 box21995_15_gram378_run32_eq (box21995_15_gram378_run64_eq))

def box21995_15_gram378 : Tree 12 := .close 83 0x746242b1769197819741b4a0b460946074ba71baa097b7a461a4a16460b2b76276427691749140919781a6b0b4a0b6906190b460946074ba71ba97b8a197a09761a4a164a06460b2b762764242b1769140919781a6b0b4a0b6906190b4609460b72074ba81b9a197a097a06498b3b25360b29781a6b061b0b690b460b72081b9b398a09798b3b25360b2a091978191b0b6908130b39898b38093b25360b290b1b351b251b051
private theorem box21995_15_gram378_checked : box21995_15_gram378.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram374_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram378_run (by decide +kernel)

def box21995_15_gram374 : Tree 12 := .split 15 0x7052753271327032b690712032107385908380537032b051325021505310 1 11 (131369348392753) box21995_15_gram375 box21995_15_gram378
private theorem box21995_15_gram374_checked : box21995_15_gram374.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram373_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram374_run box21995_15_gram374_left_eq box21995_15_gram374_right_eq box21995_15_gram375_checked box21995_15_gram378_checked

private def box21995_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram373_right.bind (run row21995Orientation.signs 19 0xb69060b27052753271327032b6907120321097b87385908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram379_run0 : Option (Grid 12) := box21995_15_gram379_run0Rows.map Grid.ofRows
private theorem box21995_15_gram379_run0_eq : (box21995_15_gram373_right.bind (run row21995Orientation.signs 19 0xb69060b27052753271327032b6907120321097b87385908380537032b251b051325021505310)) = box21995_15_gram379_run0 := by decide +kernel

private theorem box21995_15_gram379_run : box21995_15_gram373_right.bind (run row21995Orientation.signs 19 0xb69060b27052753271327032b6907120321097b87385908380537032b251b051325021505310) = box21995_15_gram379_run0 :=
  box21995_15_gram379_run0_eq

private def box21995_15_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram379_run0 0 0 1 11 (131369348392753) false).map Grid.toRows)
private def box21995_15_gram379_left : Option (Grid 12) := box21995_15_gram379_leftRows.map Grid.ofRows
private theorem box21995_15_gram379_left_eq : splitChild? row21995Orientation.signs box21995_15_gram379_run0 0 0 1 11 (131369348392753) false = box21995_15_gram379_left := by decide +kernel

private def box21995_15_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram379_run0 0 0 1 11 (131369348392753) true).map Grid.toRows)
private def box21995_15_gram379_right : Option (Grid 12) := box21995_15_gram379_rightRows.map Grid.ofRows
private theorem box21995_15_gram379_right_eq : splitChild? row21995Orientation.signs box21995_15_gram379_run0 0 0 1 11 (131369348392753) true = box21995_15_gram379_right := by decide +kernel

private def box21995_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram379_left.bind (run row21995Orientation.signs 4 0xb69060b2b251b051))).map Grid.toRows)
private def box21995_15_gram380_run0 : Option (Grid 12) := box21995_15_gram380_run0Rows.map Grid.ofRows
private theorem box21995_15_gram380_run0_eq : (box21995_15_gram379_left.bind (run row21995Orientation.signs 4 0xb69060b2b251b051)) = box21995_15_gram380_run0 := by decide +kernel

private theorem box21995_15_gram380_run : box21995_15_gram379_left.bind (run row21995Orientation.signs 4 0xb69060b2b251b051) = box21995_15_gram380_run0 :=
  box21995_15_gram380_run0_eq

private def box21995_15_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram380_run0 0 0 0 5 (185525263623367) false).map Grid.toRows)
private def box21995_15_gram380_left : Option (Grid 12) := box21995_15_gram380_leftRows.map Grid.ofRows
private theorem box21995_15_gram380_left_eq : splitChild? row21995Orientation.signs box21995_15_gram380_run0 0 0 0 5 (185525263623367) false = box21995_15_gram380_left := by decide +kernel

private def box21995_15_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram380_run0 0 0 0 5 (185525263623367) true).map Grid.toRows)
private def box21995_15_gram380_right : Option (Grid 12) := box21995_15_gram380_rightRows.map Grid.ofRows
private theorem box21995_15_gram380_right_eq : splitChild? row21995Orientation.signs box21995_15_gram380_run0 0 0 0 5 (185525263623367) true = box21995_15_gram380_right := by decide +kernel

private def box21995_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram380_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba97b8a097a06460b27052b73275327132409197817321a6b091b0b690b4609460b72071203210738598b39083805360b2753290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram381_run0 : Option (Grid 12) := box21995_15_gram381_run0Rows.map Grid.ofRows
private theorem box21995_15_gram381_run0_eq : (box21995_15_gram380_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba97b8a097a06460b27052b73275327132409197817321a6b091b0b690b4609460b72071203210738598b39083805360b2753290b1b351b251b051325021505310)) = box21995_15_gram381_run0 := by decide +kernel

private def box21995_15_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram381_run0.bind (run row21995Orientation.signs 18 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba))).map Grid.toRows)
private def box21995_15_gram381_run32 : Option (Grid 12) := box21995_15_gram381_run32Rows.map Grid.ofRows
private theorem box21995_15_gram381_run32_eq : (box21995_15_gram381_run0.bind (run row21995Orientation.signs 18 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba)) = box21995_15_gram381_run32 := by decide +kernel

private theorem box21995_15_gram381_run : box21995_15_gram380_left.bind (run row21995Orientation.signs 50 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba97b8a097a06460b27052b73275327132409197817321a6b091b0b690b4609460b72071203210738598b39083805360b2753290b1b351b251b051325021505310) = box21995_15_gram381_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba97b8a097a06460b27052b73275327132409197817321a6b091b0b690b4609460b72071203210738598b39083805360b2753290b1b351b251b051325021505310 box21995_15_gram381_run0_eq (box21995_15_gram381_run32_eq)

def box21995_15_gram381 : Tree 12 := .close 50 0x9741946074ba71ba97b8a197b7a4a194a16461b274914091a6b0b4a0b4609460b72074ba97b8a097a06460b27052b73275327132409197817321a6b091b0b690b4609460b72071203210738598b39083805360b2753290b1b351b251b051325021505310
private theorem box21995_15_gram381_checked : box21995_15_gram381.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram380_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram381_run (by decide +kernel)

private def box21995_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram380_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097a06460b27052b7327532409197817321a6b091b0b690b4609460b7207120321097b8738598b39083805360b2b73275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_15_gram382_run0 : Option (Grid 12) := box21995_15_gram382_run0Rows.map Grid.ofRows
private theorem box21995_15_gram382_run0_eq : (box21995_15_gram380_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097a06460b27052b7327532409197817321a6b091b0b690b4609460b7207120321097b8738598b39083805360b2b73275327132b351b251b0517321325021505310)) = box21995_15_gram382_run0 := by decide +kernel

private def box21995_15_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram382_run0.bind (run row21995Orientation.signs 22 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097))).map Grid.toRows)
private def box21995_15_gram382_run32 : Option (Grid 12) := box21995_15_gram382_run32Rows.map Grid.ofRows
private theorem box21995_15_gram382_run32_eq : (box21995_15_gram382_run0.bind (run row21995Orientation.signs 22 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097)) = box21995_15_gram382_run32 := by decide +kernel

private theorem box21995_15_gram382_run : box21995_15_gram380_right.bind (run row21995Orientation.signs 54 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097a06460b27052b7327532409197817321a6b091b0b690b4609460b7207120321097b8738598b39083805360b2b73275327132b351b251b0517321325021505310) = box21995_15_gram382_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097a06460b27052b7327532409197817321a6b091b0b690b4609460b7207120321097b8738598b39083805360b2b73275327132b351b251b0517321325021505310 box21995_15_gram382_run0_eq (box21995_15_gram382_run32_eq)

def box21995_15_gram382 : Tree 12 := .close 54 0x9741946074ba71ba97b8a197b7a4a194a16461b260b274914091a6b0b4a0b690b4609460b72074ba97b8a097a06460b27052b7327532409197817321a6b091b0b690b4609460b7207120321097b8738598b39083805360b2b73275327132b351b251b0517321325021505310
private theorem box21995_15_gram382_checked : box21995_15_gram382.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram380_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram382_run (by decide +kernel)

def box21995_15_gram380 : Tree 12 := .split 4 0xb69060b2b251b051 0 5 (185525263623367) box21995_15_gram381 box21995_15_gram382
private theorem box21995_15_gram380_checked : box21995_15_gram380.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram379_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram380_run box21995_15_gram380_left_eq box21995_15_gram380_right_eq box21995_15_gram381_checked box21995_15_gram382_checked

private def box21995_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram379_right.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097a06498b38193b25360b240919781a6b0b6909460b72081b9b398a09798b3b25360b2a091978191b0b690b398a09798b3b25360b290b19781b351b251b05191b0))).map Grid.toRows)
private def box21995_15_gram383_run0 : Option (Grid 12) := box21995_15_gram383_run0Rows.map Grid.ofRows
private theorem box21995_15_gram383_run0_eq : (box21995_15_gram379_right.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097a06498b38193b25360b240919781a6b0b6909460b72081b9b398a09798b3b25360b2a091978191b0b690b398a09798b3b25360b290b19781b351b251b05191b0)) = box21995_15_gram383_run0 := by decide +kernel

private def box21995_15_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram383_run0.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097))).map Grid.toRows)
private def box21995_15_gram383_run32 : Option (Grid 12) := box21995_15_gram383_run32Rows.map Grid.ofRows
private theorem box21995_15_gram383_run32_eq : (box21995_15_gram383_run0.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097)) = box21995_15_gram383_run32 := by decide +kernel

private def box21995_15_gram383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram383_run32.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064))).map Grid.toRows)
private def box21995_15_gram383_run64 : Option (Grid 12) := box21995_15_gram383_run64Rows.map Grid.ofRows
private theorem box21995_15_gram383_run64_eq : (box21995_15_gram383_run32.bind (run row21995Orientation.signs 32 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064)) = box21995_15_gram383_run64 := by decide +kernel

private def box21995_15_gram383_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram383_run64.bind (run row21995Orientation.signs 24 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460))).map Grid.toRows)
private def box21995_15_gram383_run96 : Option (Grid 12) := box21995_15_gram383_run96Rows.map Grid.ofRows
private theorem box21995_15_gram383_run96_eq : (box21995_15_gram383_run64.bind (run row21995Orientation.signs 24 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460)) = box21995_15_gram383_run96 := by decide +kernel

private theorem box21995_15_gram383_run : box21995_15_gram379_right.bind (run row21995Orientation.signs 120 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097a06498b38193b25360b240919781a6b0b6909460b72081b9b398a09798b3b25360b2a091978191b0b690b398a09798b3b25360b290b19781b351b251b05191b0) = box21995_15_gram383_run96 :=
  run_from_eq row21995Orientation.signs 32 88 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097a06498b38193b25360b240919781a6b0b6909460b72081b9b398a09798b3b25360b2a091978191b0b690b398a09798b3b25360b290b19781b351b251b05191b0 box21995_15_gram383_run0_eq (run_from_eq row21995Orientation.signs 32 56 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097 box21995_15_gram383_run32_eq (run_from_eq row21995Orientation.signs 32 24 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064 box21995_15_gram383_run64_eq (box21995_15_gram383_run96_eq)))

def box21995_15_gram383 : Tree 12 := .close 120 0x746242b176919741b4a074ba71ba97b8a097b7a461a4a194a174a164b76276917491409197819741a6b0b4a0b690b460946074ba71baa097b7a461a4a164a064819360b2b762764242b17691749140919781a6b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a06498b3b25360b274914091a6b061b0b4a0b6906190b4609460b72074ba97b8b398a097a06498b3b25360b240919781a6b0b690b4609460b72081b997b8b398a097a06498b38193b25360b240919781a6b0b6909460b72081b9b398a09798b3b25360b2a091978191b0b690b398a09798b3b25360b290b19781b351b251b05191b0
private theorem box21995_15_gram383_checked : box21995_15_gram383.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram379_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram383_run (by decide +kernel)

def box21995_15_gram379 : Tree 12 := .split 19 0xb69060b27052753271327032b6907120321097b87385908380537032b251b051325021505310 1 11 (131369348392753) box21995_15_gram380 box21995_15_gram383
private theorem box21995_15_gram379_checked : box21995_15_gram379.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram373_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram379_run box21995_15_gram379_left_eq box21995_15_gram379_right_eq box21995_15_gram380_checked box21995_15_gram383_checked

def box21995_15_gram373 : Tree 12 := .split 1 0x98b1 0 5 (182839308731581) box21995_15_gram374 box21995_15_gram379
theorem box21995_15_gram373_checked : box21995_15_gram373.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram357_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram373_run box21995_15_gram373_left_eq box21995_15_gram373_right_eq box21995_15_gram374_checked box21995_15_gram379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
