module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.box12184_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.box12184_9_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.box12184_9_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.box12184_9_gram48

/-! # Gram checks for row 12184 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_9_gram32 : Tree 12 := .split 0 0x0 0 5 (161441033371359) box12184_9_gram33 box12184_9_gram48
private theorem box12184_9_gram32_checked : box12184_9_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram32_run box12184_9_gram32_left_eq box12184_9_gram32_right_eq box12184_9_gram33_checked box12184_9_gram48_checked

def box12184_9_gram10 : Tree 12 := .split 2 0xa0526052 0 7 (117528569079968) box12184_9_gram11 box12184_9_gram32
private theorem box12184_9_gram10_checked : box12184_9_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram10_run box12184_9_gram10_left_eq box12184_9_gram10_right_eq box12184_9_gram11_checked box12184_9_gram32_checked

def box12184_9_gram0 : Tree 12 := .split 13 0x32102130321021303210213065b2321086b953a782b6a2b587a3 0 5 (115399824534877) box12184_9_gram1 box12184_9_gram10
private theorem box12184_9_gram0_checked : box12184_9_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_start = true :=
  Tree.checkToFrom_split_eq box12184_9_gram0_run box12184_9_gram0_left_eq box12184_9_gram0_right_eq box12184_9_gram1_checked box12184_9_gram10_checked

def box12184_9 : CoherenceTree 12 := .box box12184_9_gram0

theorem box12184_9_checked : box12184_9.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12184_9_gram0)
    box12184_9_start_eq box12184_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
