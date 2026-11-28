module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.box27029_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.box27029_0_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box00.box27029_0_gram26

/-! # Gram checks for row 27029 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_0_gram4 : Tree 12 := .split 0 0x0 1 11 (118048919152326) box27029_0_gram5 box27029_0_gram26
private theorem box27029_0_gram4_checked : box27029_0_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_0_gram4_run box27029_0_gram4_left_eq box27029_0_gram4_right_eq box27029_0_gram5_checked box27029_0_gram26_checked

def box27029_0_gram0 : Tree 12 := .split 5 0x54103210b35250212150 3 11 (-101799899968147) box27029_0_gram1 box27029_0_gram4
private theorem box27029_0_gram0_checked : box27029_0_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_0_start = true :=
  Tree.checkToFrom_split_eq box27029_0_gram0_run box27029_0_gram0_left_eq box27029_0_gram0_right_eq box27029_0_gram1_checked box27029_0_gram4_checked

def box27029_0 : CoherenceTree 12 := .box box27029_0_gram0

theorem box27029_0_checked : box27029_0.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27029_0_gram0)
    box27029_0_start_eq box27029_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
