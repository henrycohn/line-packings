module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.box30312_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.box30312_0_gram30

/-! # Gram checks for row 30312 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_0_gram0 : Tree 12 := .split 6 0x98a48194a49898a432703120 1 6 (36233189370348) box30312_0_gram1 box30312_0_gram30
private theorem box30312_0_gram0_checked : box30312_0_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_start = true :=
  Tree.checkToFrom_split_eq box30312_0_gram0_run box30312_0_gram0_left_eq box30312_0_gram0_right_eq box30312_0_gram1_checked box30312_0_gram30_checked

def box30312_0 : CoherenceTree 12 := .box box30312_0_gram0

theorem box30312_0_checked : box30312_0.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30312_0_gram0)
    box30312_0_start_eq box30312_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
