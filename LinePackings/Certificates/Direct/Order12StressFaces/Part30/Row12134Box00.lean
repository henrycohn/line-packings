module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.box12134_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.box12134_0_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.box12134_0_gram88

/-! # Gram checks for row 12134 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_0_gram1 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box12134_0_gram2 box12134_0_gram39
private theorem box12134_0_gram1_checked : box12134_0_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram1_run box12134_0_gram1_left_eq box12134_0_gram1_right_eq box12134_0_gram2_checked box12134_0_gram39_checked

def box12134_0_gram0 : Tree 12 := .split 6 0x32102130321065b221303210 3 9 (108883598559678) box12134_0_gram1 box12134_0_gram88
private theorem box12134_0_gram0_checked : box12134_0_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_start = true :=
  Tree.checkToFrom_split_eq box12134_0_gram0_run box12134_0_gram0_left_eq box12134_0_gram0_right_eq box12134_0_gram1_checked box12134_0_gram88_checked

def box12134_0 : CoherenceTree 12 := .box box12134_0_gram0

theorem box12134_0_checked : box12134_0.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12134_0_gram0)
    box12134_0_start_eq box12134_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
