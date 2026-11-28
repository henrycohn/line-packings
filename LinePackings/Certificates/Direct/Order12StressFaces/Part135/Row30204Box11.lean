module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11.box30204_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11.box30204_11_gram18

/-! # Gram checks for row 30204 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30204_11_gram0 : Tree 12 := .split 6 0x98a682a642a661945364a072 3 4 (80735492289545) box30204_11_gram1 box30204_11_gram18
private theorem box30204_11_gram0_checked : box30204_11_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_start = true :=
  Tree.checkToFrom_split_eq box30204_11_gram0_run box30204_11_gram0_left_eq box30204_11_gram0_right_eq box30204_11_gram1_checked box30204_11_gram18_checked

def box30204_11 : CoherenceTree 12 := .box box30204_11_gram0

theorem box30204_11_checked : box30204_11.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30204_11_gram0)
    box30204_11_start_eq box30204_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
