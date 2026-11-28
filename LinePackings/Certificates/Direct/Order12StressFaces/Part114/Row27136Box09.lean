module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.box27136_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.box27136_9_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.box27136_9_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.box27136_9_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.box27136_9_gram72

/-! # Gram checks for row 27136 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_9_gram23 : Tree 12 := .split 0 0x0 4 7 (-53081260613353) box27136_9_gram24 box27136_9_gram49
private theorem box27136_9_gram23_checked : box27136_9_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram23_run box27136_9_gram23_left_eq box27136_9_gram23_right_eq box27136_9_gram24_checked box27136_9_gram49_checked

def box27136_9_gram22 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (162505405643904) box27136_9_gram23 box27136_9_gram72
private theorem box27136_9_gram22_checked : box27136_9_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram22_run box27136_9_gram22_left_eq box27136_9_gram22_right_eq box27136_9_gram23_checked box27136_9_gram72_checked

def box27136_9_gram20 : Tree 12 := .split 0 0x0 4 7 (-82845114364792) box27136_9_gram21 box27136_9_gram22
private theorem box27136_9_gram20_checked : box27136_9_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram20_run box27136_9_gram20_left_eq box27136_9_gram20_right_eq box27136_9_gram21_checked box27136_9_gram22_checked

def box27136_9_gram0 : Tree 12 := .split 16 0x21303210213032109276769221303210a69792767194ba53a043849190412130 3 7 (117528569079968) box27136_9_gram1 box27136_9_gram20
private theorem box27136_9_gram0_checked : box27136_9_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_start = true :=
  Tree.checkToFrom_split_eq box27136_9_gram0_run box27136_9_gram0_left_eq box27136_9_gram0_right_eq box27136_9_gram1_checked box27136_9_gram20_checked

def box27136_9 : CoherenceTree 12 := .box box27136_9_gram0

theorem box27136_9_checked : box27136_9.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27136_9_gram0)
    box27136_9_start_eq box27136_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
