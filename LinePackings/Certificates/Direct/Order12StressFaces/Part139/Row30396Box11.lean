module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box11.box30396_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box11.box30396_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box11.box30396_11_gram20

/-! # Gram checks for row 30396 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30396_11_gram1 : Tree 12 := .split 2 0x90866120 0 6 (49010528274594) box30396_11_gram2 box30396_11_gram13
private theorem box30396_11_gram1_checked : box30396_11_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_11_gram1_run box30396_11_gram1_left_eq box30396_11_gram1_right_eq box30396_11_gram2_checked box30396_11_gram13_checked

def box30396_11_gram0 : Tree 12 := .split 9 0x603275b9b69782953295a2637263a0637063 0 6 (70338764446860) box30396_11_gram1 box30396_11_gram20
private theorem box30396_11_gram0_checked : box30396_11_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_11_start = true :=
  Tree.checkToFrom_split_eq box30396_11_gram0_run box30396_11_gram0_left_eq box30396_11_gram0_right_eq box30396_11_gram1_checked box30396_11_gram20_checked

def box30396_11 : CoherenceTree 12 := .box box30396_11_gram0

theorem box30396_11_checked : box30396_11.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30396_11_gram0)
    box30396_11_start_eq box30396_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
