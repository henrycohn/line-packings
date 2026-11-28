module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.box12184_15_gram130

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_15_gram47 : Tree 12 := .split 2 0x60757130 0 5 (198459952293449) box12184_15_gram48 box12184_15_gram55
private theorem box12184_15_gram47_checked : box12184_15_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram47_run box12184_15_gram47_left_eq box12184_15_gram47_right_eq box12184_15_gram48_checked box12184_15_gram55_checked

def box12184_15_gram41 : Tree 12 := .split 1 0x6120 0 7 (99733248854096) box12184_15_gram42 box12184_15_gram47
private theorem box12184_15_gram41_checked : box12184_15_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram41_run box12184_15_gram41_left_eq box12184_15_gram41_right_eq box12184_15_gram42_checked box12184_15_gram47_checked

def box12184_15_gram29 : Tree 12 := .split 1 0x2170 0 5 (187221046937459) box12184_15_gram30 box12184_15_gram41
private theorem box12184_15_gram29_checked : box12184_15_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram29_run box12184_15_gram29_left_eq box12184_15_gram29_right_eq box12184_15_gram30_checked box12184_15_gram41_checked

def box12184_15_gram25 : Tree 12 := .split 2 0xa0526052 0 7 (77740127095028) box12184_15_gram26 box12184_15_gram29
private theorem box12184_15_gram25_checked : box12184_15_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram25_run box12184_15_gram25_left_eq box12184_15_gram25_right_eq box12184_15_gram26_checked box12184_15_gram29_checked

def box12184_15_gram19 : Tree 12 := .split 0 0x0 0 5 (164743236225479) box12184_15_gram20 box12184_15_gram25
private theorem box12184_15_gram19_checked : box12184_15_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram19_run box12184_15_gram19_left_eq box12184_15_gram19_right_eq box12184_15_gram20_checked box12184_15_gram25_checked

def box12184_15_gram83 : Tree 12 := .split 2 0x63706075 0 5 (142265425513499) box12184_15_gram84 box12184_15_gram95
private theorem box12184_15_gram83_checked : box12184_15_gram83.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram83_run box12184_15_gram83_left_eq box12184_15_gram83_right_eq box12184_15_gram84_checked box12184_15_gram95_checked

def box12184_15_gram61 : Tree 12 := .split 0 0x0 0 7 (165712614131302) box12184_15_gram62 box12184_15_gram83
private theorem box12184_15_gram61_checked : box12184_15_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram61_run box12184_15_gram61_left_eq box12184_15_gram61_right_eq box12184_15_gram62_checked box12184_15_gram83_checked

def box12184_15_gram103 : Tree 12 := .split 0 0x0 0 5 (187221046937459) box12184_15_gram104 box12184_15_gram123
private theorem box12184_15_gram103_checked : box12184_15_gram103.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram103_run box12184_15_gram103_left_eq box12184_15_gram103_right_eq box12184_15_gram104_checked box12184_15_gram123_checked

def box12184_15_gram102 : Tree 12 := .split 1 0x6075 0 7 (161602142945513) box12184_15_gram103 box12184_15_gram130
private theorem box12184_15_gram102_checked : box12184_15_gram102.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram102_run box12184_15_gram102_left_eq box12184_15_gram102_right_eq box12184_15_gram103_checked box12184_15_gram130_checked

def box12184_15_gram60 : Tree 12 := .split 0 0x0 0 5 (164743236225479) box12184_15_gram61 box12184_15_gram102
private theorem box12184_15_gram60_checked : box12184_15_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram60_run box12184_15_gram60_left_eq box12184_15_gram60_right_eq box12184_15_gram61_checked box12184_15_gram102_checked

def box12184_15_gram18 : Tree 12 := .split 2 0xa0526052 0 7 (121726370613165) box12184_15_gram19 box12184_15_gram60
private theorem box12184_15_gram18_checked : box12184_15_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram18_run box12184_15_gram18_left_eq box12184_15_gram18_right_eq box12184_15_gram19_checked box12184_15_gram60_checked

def box12184_15_gram0 : Tree 12 := .split 13 0x321072baa2b5b26565b221303210b3a853a751a782b6b2652130 0 5 (119787614801520) box12184_15_gram1 box12184_15_gram18
private theorem box12184_15_gram0_checked : box12184_15_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_start = true :=
  Tree.checkToFrom_split_eq box12184_15_gram0_run box12184_15_gram0_left_eq box12184_15_gram0_right_eq box12184_15_gram1_checked box12184_15_gram18_checked

def box12184_15 : CoherenceTree 12 := .box box12184_15_gram0

theorem box12184_15_checked : box12184_15.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12184_15_gram0)
    box12184_15_start_eq box12184_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
