module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.box27136_11_gram92

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_11_gram59 : Tree 12 := .split 0 0x0 3 7 (141247229609602) box27136_11_gram60 box27136_11_gram69
private theorem box27136_11_gram59_checked : box27136_11_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram59_run box27136_11_gram59_left_eq box27136_11_gram59_right_eq box27136_11_gram60_checked box27136_11_gram69_checked

def box27136_11_gram29 : Tree 12 := .split 0 0x0 4 7 (-54092937986470) box27136_11_gram30 box27136_11_gram59
private theorem box27136_11_gram29_checked : box27136_11_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram29_run box27136_11_gram29_left_eq box27136_11_gram29_right_eq box27136_11_gram30_checked box27136_11_gram59_checked

def box27136_11_gram28 : Tree 12 := .split 0 0x0 3 7 (163571857746970) box27136_11_gram29 box27136_11_gram92
private theorem box27136_11_gram28_checked : box27136_11_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram28_run box27136_11_gram28_left_eq box27136_11_gram28_right_eq box27136_11_gram29_checked box27136_11_gram92_checked

def box27136_11_gram26 : Tree 12 := .split 0 0x0 4 7 (-82689905567842) box27136_11_gram27 box27136_11_gram28
private theorem box27136_11_gram26_checked : box27136_11_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram26_run box27136_11_gram26_left_eq box27136_11_gram26_right_eq box27136_11_gram27_checked box27136_11_gram28_checked

def box27136_11_gram0 : Tree 12 := .split 15 0x2130321021303210927676922130321042979276719454a3a04384919041 3 7 (118922601472234) box27136_11_gram1 box27136_11_gram26
private theorem box27136_11_gram0_checked : box27136_11_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_start = true :=
  Tree.checkToFrom_split_eq box27136_11_gram0_run box27136_11_gram0_left_eq box27136_11_gram0_right_eq box27136_11_gram1_checked box27136_11_gram26_checked

def box27136_11 : CoherenceTree 12 := .box box27136_11_gram0

theorem box27136_11_checked : box27136_11.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27136_11_gram0)
    box27136_11_start_eq box27136_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
