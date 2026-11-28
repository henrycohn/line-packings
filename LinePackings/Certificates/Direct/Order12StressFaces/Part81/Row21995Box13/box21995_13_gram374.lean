module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram373_left.bind (run row21995Orientation.signs 23 0x213071203210738582537532713270322130321021303210738598b32130321021308053b351b051325021505310))).map Grid.toRows)
private def box21995_13_gram374_run0 : Option (Grid 12) := box21995_13_gram374_run0Rows.map Grid.ofRows
private theorem box21995_13_gram374_run0_eq : (box21995_13_gram373_left.bind (run row21995Orientation.signs 23 0x213071203210738582537532713270322130321021303210738598b32130321021308053b351b051325021505310)) = box21995_13_gram374_run0 := by decide +kernel

private theorem box21995_13_gram374_run : box21995_13_gram373_left.bind (run row21995Orientation.signs 23 0x213071203210738582537532713270322130321021303210738598b32130321021308053b351b051325021505310) = box21995_13_gram374_run0 :=
  box21995_13_gram374_run0_eq

private def box21995_13_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram374_run0 0 0 1 11 (131621663323915) false).map Grid.toRows)
private def box21995_13_gram374_left : Option (Grid 12) := box21995_13_gram374_leftRows.map Grid.ofRows
private theorem box21995_13_gram374_left_eq : splitChild? row21995Orientation.signs box21995_13_gram374_run0 0 0 1 11 (131621663323915) false = box21995_13_gram374_left := by decide +kernel

private def box21995_13_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram374_run0 0 0 1 11 (131621663323915) true).map Grid.toRows)
private def box21995_13_gram374_right : Option (Grid 12) := box21995_13_gram374_rightRows.map Grid.ofRows
private theorem box21995_13_gram374_right_eq : splitChild? row21995Orientation.signs box21995_13_gram374_run0 0 0 1 11 (131621663323915) true = box21995_13_gram374_right := by decide +kernel

private def box21995_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram374_left.bind (run row21995Orientation.signs 32 0xa064a6b0a064a6b0b460a064a6b0b69060b2b69060b2b69060b2b690a09760b2a0919781b690a197a09798b360b2b32191b0b6908130b720b31097b8809360b2b73290b1b251b051b690))).map Grid.toRows)
private def box21995_13_gram375_run0 : Option (Grid 12) := box21995_13_gram375_run0Rows.map Grid.ofRows
private theorem box21995_13_gram375_run0_eq : (box21995_13_gram374_left.bind (run row21995Orientation.signs 32 0xa064a6b0a064a6b0b460a064a6b0b69060b2b69060b2b69060b2b690a09760b2a0919781b690a197a09798b360b2b32191b0b6908130b720b31097b8809360b2b73290b1b251b051b690)) = box21995_13_gram375_run0 := by decide +kernel

private def box21995_13_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram375_run0.bind (run row21995Orientation.signs 5 0xa064a6b0a064a6b0b460))).map Grid.toRows)
private def box21995_13_gram375_run32 : Option (Grid 12) := box21995_13_gram375_run32Rows.map Grid.ofRows
private theorem box21995_13_gram375_run32_eq : (box21995_13_gram375_run0.bind (run row21995Orientation.signs 5 0xa064a6b0a064a6b0b460)) = box21995_13_gram375_run32 := by decide +kernel

private theorem box21995_13_gram375_run : box21995_13_gram374_left.bind (run row21995Orientation.signs 37 0xa064a6b0a064a6b0b460a064a6b0b69060b2b69060b2b69060b2b690a09760b2a0919781b690a197a09798b360b2b32191b0b6908130b720b31097b8809360b2b73290b1b251b051b690) = box21995_13_gram375_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa064a6b0a064a6b0b460a064a6b0b69060b2b69060b2b69060b2b690a09760b2a0919781b690a197a09798b360b2b32191b0b6908130b720b31097b8809360b2b73290b1b251b051b690 box21995_13_gram375_run0_eq (box21995_13_gram375_run32_eq)

private def box21995_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram375_run32 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box21995_13_gram375_left : Option (Grid 12) := box21995_13_gram375_leftRows.map Grid.ofRows
private theorem box21995_13_gram375_left_eq : splitChild? row21995Orientation.signs box21995_13_gram375_run32 0 0 0 5 (171367242271372) false = box21995_13_gram375_left := by decide +kernel

private def box21995_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram375_run32 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box21995_13_gram375_right : Option (Grid 12) := box21995_13_gram375_rightRows.map Grid.ofRows
private theorem box21995_13_gram375_right_eq : splitChild? row21995Orientation.signs box21995_13_gram375_run32 0 0 0 5 (171367242271372) true = box21995_13_gram375_right := by decide +kernel

private def box21995_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram375_left.bind (run row21995Orientation.signs 32 0x74bab762b462764242b17691b491749197819471b25191b061b0b690b4609460813021307120321074ba97b898b3809361b260b2b732713290b1b351b251b051b321735021505310))).map Grid.toRows)
private def box21995_13_gram376_run0 : Option (Grid 12) := box21995_13_gram376_run0Rows.map Grid.ofRows
private theorem box21995_13_gram376_run0_eq : (box21995_13_gram375_left.bind (run row21995Orientation.signs 32 0x74bab762b462764242b17691b491749197819471b25191b061b0b690b4609460813021307120321074ba97b898b3809361b260b2b732713290b1b351b251b051b321735021505310)) = box21995_13_gram376_run0 := by decide +kernel

private def box21995_13_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram376_run0.bind (run row21995Orientation.signs 4 0x74bab762b4627642))).map Grid.toRows)
private def box21995_13_gram376_run32 : Option (Grid 12) := box21995_13_gram376_run32Rows.map Grid.ofRows
private theorem box21995_13_gram376_run32_eq : (box21995_13_gram376_run0.bind (run row21995Orientation.signs 4 0x74bab762b4627642)) = box21995_13_gram376_run32 := by decide +kernel

private theorem box21995_13_gram376_run : box21995_13_gram375_left.bind (run row21995Orientation.signs 36 0x74bab762b462764242b17691b491749197819471b25191b061b0b690b4609460813021307120321074ba97b898b3809361b260b2b732713290b1b351b251b051b321735021505310) = box21995_13_gram376_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x74bab762b462764242b17691b491749197819471b25191b061b0b690b4609460813021307120321074ba97b898b3809361b260b2b732713290b1b351b251b051b321735021505310 box21995_13_gram376_run0_eq (box21995_13_gram376_run32_eq)

def box21995_13_gram376 : Tree 12 := .close 36 0x74bab762b462764242b17691b491749197819471b25191b061b0b690b4609460813021307120321074ba97b898b3809361b260b2b732713290b1b351b251b051b321735021505310
private theorem box21995_13_gram376_checked : box21995_13_gram376.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram375_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram376_run (by decide +kernel)

private def box21995_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram375_right.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a06461b260b2b73240919781b251b3217321a6b091b0b690b46094602130b7207120321097b87385a06498b360b2b7327132b351b251b051b3217321a6b021505310))).map Grid.toRows)
private def box21995_13_gram377_run0 : Option (Grid 12) := box21995_13_gram377_run0Rows.map Grid.ofRows
private theorem box21995_13_gram377_run0_eq : (box21995_13_gram375_right.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a06461b260b2b73240919781b251b3217321a6b091b0b690b46094602130b7207120321097b87385a06498b360b2b7327132b351b251b051b3217321a6b021505310)) = box21995_13_gram377_run0 := by decide +kernel

private def box21995_13_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram377_run0.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a064))).map Grid.toRows)
private def box21995_13_gram377_run32 : Option (Grid 12) := box21995_13_gram377_run32Rows.map Grid.ofRows
private theorem box21995_13_gram377_run32_eq : (box21995_13_gram377_run0.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a064)) = box21995_13_gram377_run32 := by decide +kernel

private def box21995_13_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram377_run32.bind (run row21995Orientation.signs 6 0x97419460712074ba71ba97b8))).map Grid.toRows)
private def box21995_13_gram377_run64 : Option (Grid 12) := box21995_13_gram377_run64Rows.map Grid.ofRows
private theorem box21995_13_gram377_run64_eq : (box21995_13_gram377_run32.bind (run row21995Orientation.signs 6 0x97419460712074ba71ba97b8)) = box21995_13_gram377_run64 := by decide +kernel

private theorem box21995_13_gram377_run : box21995_13_gram375_right.bind (run row21995Orientation.signs 70 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a06461b260b2b73240919781b251b3217321a6b091b0b690b46094602130b7207120321097b87385a06498b360b2b7327132b351b251b051b3217321a6b021505310) = box21995_13_gram377_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a06461b260b2b73240919781b251b3217321a6b091b0b690b46094602130b7207120321097b87385a06498b360b2b7327132b351b251b051b3217321a6b021505310 box21995_13_gram377_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a064 box21995_13_gram377_run32_eq (box21995_13_gram377_run64_eq))

def box21995_13_gram377 : Tree 12 := .close 70 0x97419460712074ba71ba97b82196b7a461a4a174a1649283825361b260b2b762764242b17691749140919781b251a6b061b0b4a0b690b460946021307120321074ba71baa197a097a164a06461b260b2b73240919781b251b3217321a6b091b0b690b46094602130b7207120321097b87385a06498b360b2b7327132b351b251b051b3217321a6b021505310
private theorem box21995_13_gram377_checked : box21995_13_gram377.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram375_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram377_run (by decide +kernel)

def box21995_13_gram375 : Tree 12 := .split 37 0xa064a6b0a064a6b0b460a064a6b0b69060b2b69060b2b69060b2b690a09760b2a0919781b690a197a09798b360b2b32191b0b6908130b720b31097b8809360b2b73290b1b251b051b690 0 5 (171367242271372) box21995_13_gram376 box21995_13_gram377
private theorem box21995_13_gram375_checked : box21995_13_gram375.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram374_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram375_run box21995_13_gram375_left_eq box21995_13_gram375_right_eq box21995_13_gram376_checked box21995_13_gram377_checked

private def box21995_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram374_right.bind (run row21995Orientation.signs 32 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310921081b997b8b398a097b253705360b2738298b1b091a091b781978191b0b690b39082308130b310a1b998b3809360b290b1b691b351b251b05191b061b0b690))).map Grid.toRows)
private def box21995_13_gram378_run0 : Option (Grid 12) := box21995_13_gram378_run0Rows.map Grid.ofRows
private theorem box21995_13_gram378_run0_eq : (box21995_13_gram374_right.bind (run row21995Orientation.signs 32 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310921081b997b8b398a097b253705360b2738298b1b091a091b781978191b0b690b39082308130b310a1b998b3809360b290b1b691b351b251b05191b061b0b690)) = box21995_13_gram378_run0 := by decide +kernel

private def box21995_13_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram378_run0.bind (run row21995Orientation.signs 32 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310))).map Grid.toRows)
private def box21995_13_gram378_run32 : Option (Grid 12) := box21995_13_gram378_run32Rows.map Grid.ofRows
private theorem box21995_13_gram378_run32_eq : (box21995_13_gram378_run0.bind (run row21995Orientation.signs 32 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310)) = box21995_13_gram378_run32 := by decide +kernel

private def box21995_13_gram378_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram378_run32.bind (run row21995Orientation.signs 12 0x764242b17691978197416190b460946074ba71ba42874296))).map Grid.toRows)
private def box21995_13_gram378_run64 : Option (Grid 12) := box21995_13_gram378_run64Rows.map Grid.ofRows
private theorem box21995_13_gram378_run64_eq : (box21995_13_gram378_run32.bind (run row21995Orientation.signs 12 0x764242b17691978197416190b460946074ba71ba42874296)) = box21995_13_gram378_run64 := by decide +kernel

private theorem box21995_13_gram378_run : box21995_13_gram374_right.bind (run row21995Orientation.signs 76 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310921081b997b8b398a097b253705360b2738298b1b091a091b781978191b0b690b39082308130b310a1b998b3809360b290b1b691b351b251b05191b061b0b690) = box21995_13_gram378_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310921081b997b8b398a097b253705360b2738298b1b091a091b781978191b0b690b39082308130b310a1b998b3809360b290b1b691b351b251b05191b061b0b690 box21995_13_gram378_run0_eq (run_from_eq row21995Orientation.signs 32 12 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310 box21995_13_gram378_run32_eq (box21995_13_gram378_run64_eq))

def box21995_13_gram378 : Tree 12 := .close 76 0x764242b17691978197416190b460946074ba71ba42874296b7a461a4a194a16460b2b732849174914091a9b0a6b094b0b4a0b6906190b460946074ba81b9a197a0978475a064b25360b2b7329781a6b091b0b690b460b310921081b997b8b398a097b253705360b2738298b1b091a091b781978191b0b690b39082308130b310a1b998b3809360b290b1b691b351b251b05191b061b0b690
private theorem box21995_13_gram378_checked : box21995_13_gram378.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram374_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram378_run (by decide +kernel)

def box21995_13_gram374 : Tree 12 := .split 23 0x213071203210738582537532713270322130321021303210738598b32130321021308053b351b051325021505310 1 11 (131621663323915) box21995_13_gram375 box21995_13_gram378
theorem box21995_13_gram374_checked : box21995_13_gram374.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram373_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram374_run box21995_13_gram374_left_eq box21995_13_gram374_right_eq box21995_13_gram375_checked box21995_13_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
