module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.box22839_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.box22839_0_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00.box22839_0_gram36

/-! # Gram checks for row 22839 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_0_gram16 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 4 5 (157739010438956) box22839_0_gram17 box22839_0_gram36
private theorem box22839_0_gram16_checked : box22839_0_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_0_gram16_run box22839_0_gram16_left_eq box22839_0_gram16_right_eq box22839_0_gram17_checked box22839_0_gram36_checked

def box22839_0_gram0 : Tree 12 := .split 14 0xa39898a3215321303210b8a9a398b9a6215385718531649021303210 4 5 (111320701832466) box22839_0_gram1 box22839_0_gram16
private theorem box22839_0_gram0_checked : box22839_0_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_0_start = true :=
  Tree.checkToFrom_split_eq box22839_0_gram0_run box22839_0_gram0_left_eq box22839_0_gram0_right_eq box22839_0_gram1_checked box22839_0_gram16_checked

def box22839_0 : CoherenceTree 12 := .box box22839_0_gram0

theorem box22839_0_checked : box22839_0.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box22839_0_gram0)
    box22839_0_start_eq box22839_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
