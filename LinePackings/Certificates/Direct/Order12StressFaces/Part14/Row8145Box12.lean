module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.box8145_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.box8145_12_gram16

/-! # Gram checks for row 8145 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_12_gram0 : Tree 12 := .split 51 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba86ba85bab8a9a9b8a7b897b896b8ba98a798b598a498214098ba85bab8a9a9b8ba98b5984021214098ba85bab8a986a9a9b8ba98b598b8979342514240212140 1 5 (69002299237205) box8145_12_gram1 box8145_12_gram16
private theorem box8145_12_gram0_checked : box8145_12_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_start = true :=
  Tree.checkToFrom_split_eq box8145_12_gram0_run box8145_12_gram0_left_eq box8145_12_gram0_right_eq box8145_12_gram1_checked box8145_12_gram16_checked

def box8145_12 : CoherenceTree 12 := .box box8145_12_gram0

theorem box8145_12_checked : box8145_12.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box8145_12_gram0)
    box8145_12_start_eq box8145_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
