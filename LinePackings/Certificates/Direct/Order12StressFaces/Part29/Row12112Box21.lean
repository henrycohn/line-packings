module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram217
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram258
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram337
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram366
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram409
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram416
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram426
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram502
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram505
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram545
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram578
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram605
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram629
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram654
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram686
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram706
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram713
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram738
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram767
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram824
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram855
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram911
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.box12112_21_gram930

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_21_gram93 : Tree 12 := .split 1 0x6032 3 6 (-53188228579910) box12112_21_gram94 box12112_21_gram113
private theorem box12112_21_gram93_checked : box12112_21_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram93_run box12112_21_gram93_left_eq box12112_21_gram93_right_eq box12112_21_gram94_checked box12112_21_gram113_checked

def box12112_21_gram92 : Tree 12 := .split 0 0x0 2 3 (51369889570285) box12112_21_gram93 box12112_21_gram154
private theorem box12112_21_gram92_checked : box12112_21_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram92_run box12112_21_gram92_left_eq box12112_21_gram92_right_eq box12112_21_gram93_checked box12112_21_gram154_checked

def box12112_21_gram76 : Tree 12 := .split 0 0x0 2 8 (-162126409134171) box12112_21_gram77 box12112_21_gram92
private theorem box12112_21_gram76_checked : box12112_21_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram76_run box12112_21_gram76_left_eq box12112_21_gram76_right_eq box12112_21_gram77_checked box12112_21_gram92_checked

def box12112_21_gram166 : Tree 12 := .split 0 0x0 3 6 (-5726427362695) box12112_21_gram167 box12112_21_gram194
private theorem box12112_21_gram166_checked : box12112_21_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram166_run box12112_21_gram166_left_eq box12112_21_gram166_right_eq box12112_21_gram167_checked box12112_21_gram194_checked

def box12112_21_gram216 : Tree 12 := .split 1 0x2130 3 6 (-5726427362695) box12112_21_gram217 box12112_21_gram258
private theorem box12112_21_gram216_checked : box12112_21_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram216_run box12112_21_gram216_left_eq box12112_21_gram216_right_eq box12112_21_gram217_checked box12112_21_gram258_checked

def box12112_21_gram215 : Tree 12 := .split 0 0x0 2 3 (51369889570285) box12112_21_gram216 box12112_21_gram287
private theorem box12112_21_gram215_checked : box12112_21_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram215_run box12112_21_gram215_left_eq box12112_21_gram215_right_eq box12112_21_gram216_checked box12112_21_gram287_checked

def box12112_21_gram165 : Tree 12 := .split 1 0x6130 2 8 (-162126409134171) box12112_21_gram166 box12112_21_gram215
private theorem box12112_21_gram165_checked : box12112_21_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram165_run box12112_21_gram165_left_eq box12112_21_gram165_right_eq box12112_21_gram166_checked box12112_21_gram215_checked

def box12112_21_gram75 : Tree 12 := .split 1 0x6032 3 6 (-29457327971302) box12112_21_gram76 box12112_21_gram165
private theorem box12112_21_gram75_checked : box12112_21_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram75_run box12112_21_gram75_left_eq box12112_21_gram75_right_eq box12112_21_gram76_checked box12112_21_gram165_checked

def box12112_21_gram74 : Tree 12 := .split 1 0x3280 2 3 (77789176948210) box12112_21_gram75 box12112_21_gram332
private theorem box12112_21_gram74_checked : box12112_21_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram74_run box12112_21_gram74_left_eq box12112_21_gram74_right_eq box12112_21_gram75_checked box12112_21_gram332_checked

def box12112_21_gram336 : Tree 12 := .split 0 0x0 2 3 (57050201249959) box12112_21_gram337 box12112_21_gram366
private theorem box12112_21_gram336_checked : box12112_21_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram336_run box12112_21_gram336_left_eq box12112_21_gram336_right_eq box12112_21_gram337_checked box12112_21_gram366_checked

def box12112_21_gram335 : Tree 12 := .split 2 0xb2637263 2 8 (-70675871172964) box12112_21_gram336 box12112_21_gram409
private theorem box12112_21_gram335_checked : box12112_21_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram335_run box12112_21_gram335_left_eq box12112_21_gram335_right_eq box12112_21_gram336_checked box12112_21_gram409_checked

def box12112_21_gram425 : Tree 12 := .split 2 0x61306032 3 6 (-5726427362695) box12112_21_gram426 box12112_21_gram465
private theorem box12112_21_gram425_checked : box12112_21_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram425_run box12112_21_gram425_left_eq box12112_21_gram425_right_eq box12112_21_gram426_checked box12112_21_gram465_checked

def box12112_21_gram415 : Tree 12 := .split 0 0x0 2 3 (57050201249959) box12112_21_gram416 box12112_21_gram425
private theorem box12112_21_gram415_checked : box12112_21_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram414_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram415_run box12112_21_gram415_left_eq box12112_21_gram415_right_eq box12112_21_gram416_checked box12112_21_gram425_checked

def box12112_21_gram414 : Tree 12 := .split 1 0x6130 2 8 (-70675871172964) box12112_21_gram415 box12112_21_gram502
private theorem box12112_21_gram414_checked : box12112_21_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram414_run box12112_21_gram414_left_eq box12112_21_gram414_right_eq box12112_21_gram415_checked box12112_21_gram502_checked

def box12112_21_gram334 : Tree 12 := .split 1 0x6032 3 6 (-29457327971302) box12112_21_gram335 box12112_21_gram414
private theorem box12112_21_gram334_checked : box12112_21_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram334_run box12112_21_gram334_left_eq box12112_21_gram334_right_eq box12112_21_gram335_checked box12112_21_gram414_checked

def box12112_21_gram333 : Tree 12 := .split 1 0x4285 2 3 (89149800307558) box12112_21_gram334 box12112_21_gram505
private theorem box12112_21_gram333_checked : box12112_21_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram333_run box12112_21_gram333_left_eq box12112_21_gram333_right_eq box12112_21_gram334_checked box12112_21_gram505_checked

def box12112_21_gram73 : Tree 12 := .split 0 0x0 2 8 (-116401140153567) box12112_21_gram74 box12112_21_gram333
private theorem box12112_21_gram73_checked : box12112_21_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram73_run box12112_21_gram73_left_eq box12112_21_gram73_right_eq box12112_21_gram74_checked box12112_21_gram333_checked

def box12112_21_gram1 : Tree 12 := .split 0 0x0 3 6 (-76919129188517) box12112_21_gram2 box12112_21_gram73
private theorem box12112_21_gram1_checked : box12112_21_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram1_run box12112_21_gram1_left_eq box12112_21_gram1_right_eq box12112_21_gram2_checked box12112_21_gram73_checked

def box12112_21_gram577 : Tree 12 := .split 1 0x2130 3 6 (41735373854520) box12112_21_gram578 box12112_21_gram605
private theorem box12112_21_gram577_checked : box12112_21_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram577_run box12112_21_gram577_left_eq box12112_21_gram577_right_eq box12112_21_gram578_checked box12112_21_gram605_checked

def box12112_21_gram628 : Tree 12 := .split 3 0x728365322130 3 6 (41735373854520) box12112_21_gram629 box12112_21_gram654
private theorem box12112_21_gram628_checked : box12112_21_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram576_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram628_run box12112_21_gram628_left_eq box12112_21_gram628_right_eq box12112_21_gram629_checked box12112_21_gram654_checked

def box12112_21_gram576 : Tree 12 := .split 0 0x0 2 3 (51369889570285) box12112_21_gram577 box12112_21_gram628
private theorem box12112_21_gram576_checked : box12112_21_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram544_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram576_run box12112_21_gram576_left_eq box12112_21_gram576_right_eq box12112_21_gram577_checked box12112_21_gram628_checked

def box12112_21_gram544 : Tree 12 := .split 2 0x61306032 2 8 (-162126409134171) box12112_21_gram545 box12112_21_gram576
private theorem box12112_21_gram544_checked : box12112_21_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram544_run box12112_21_gram544_left_eq box12112_21_gram544_right_eq box12112_21_gram545_checked box12112_21_gram576_checked

def box12112_21_gram705 : Tree 12 := .split 1 0x6582 2 3 (51369889570285) box12112_21_gram706 box12112_21_gram713
private theorem box12112_21_gram705_checked : box12112_21_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram705_run box12112_21_gram705_left_eq box12112_21_gram705_right_eq box12112_21_gram706_checked box12112_21_gram713_checked

def box12112_21_gram685 : Tree 12 := .split 1 0x6130 2 8 (-162126409134171) box12112_21_gram686 box12112_21_gram705
private theorem box12112_21_gram685_checked : box12112_21_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram543_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram685_run box12112_21_gram685_left_eq box12112_21_gram685_right_eq box12112_21_gram686_checked box12112_21_gram705_checked

def box12112_21_gram543 : Tree 12 := .split 0 0x0 3 6 (65466274463128) box12112_21_gram544 box12112_21_gram685
private theorem box12112_21_gram543_checked : box12112_21_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram543_run box12112_21_gram543_left_eq box12112_21_gram543_right_eq box12112_21_gram544_checked box12112_21_gram685_checked

def box12112_21_gram542 : Tree 12 := .split 1 0x3280 2 3 (77789176948210) box12112_21_gram543 box12112_21_gram738
private theorem box12112_21_gram542_checked : box12112_21_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram542_run box12112_21_gram542_left_eq box12112_21_gram542_right_eq box12112_21_gram543_checked box12112_21_gram738_checked

def box12112_21_gram766 : Tree 12 := .split 0 0x0 3 6 (65466274463128) box12112_21_gram767 box12112_21_gram824
private theorem box12112_21_gram766_checked : box12112_21_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram765_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram766_run box12112_21_gram766_left_eq box12112_21_gram766_right_eq box12112_21_gram767_checked box12112_21_gram824_checked

def box12112_21_gram765 : Tree 12 := .split 1 0x4285 2 3 (89319599567400) box12112_21_gram766 box12112_21_gram855
private theorem box12112_21_gram765_checked : box12112_21_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram765_run box12112_21_gram765_left_eq box12112_21_gram765_right_eq box12112_21_gram766_checked box12112_21_gram855_checked

def box12112_21_gram541 : Tree 12 := .split 1 0x8673 2 8 (-116401140153567) box12112_21_gram542 box12112_21_gram765
private theorem box12112_21_gram541_checked : box12112_21_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram541_run box12112_21_gram541_left_eq box12112_21_gram541_right_eq box12112_21_gram542_checked box12112_21_gram765_checked

def box12112_21_gram910 : Tree 12 := .split 0 0x0 2 8 (-116401140153567) box12112_21_gram911 box12112_21_gram930
private theorem box12112_21_gram910_checked : box12112_21_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram540_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram910_run box12112_21_gram910_left_eq box12112_21_gram910_right_eq box12112_21_gram911_checked box12112_21_gram930_checked

def box12112_21_gram540 : Tree 12 := .split 0 0x0 3 6 (112928075680343) box12112_21_gram541 box12112_21_gram910
private theorem box12112_21_gram540_checked : box12112_21_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram540_run box12112_21_gram540_left_eq box12112_21_gram540_right_eq box12112_21_gram541_checked box12112_21_gram910_checked

def box12112_21_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (18004473245913) box12112_21_gram1 box12112_21_gram540
private theorem box12112_21_gram0_checked : box12112_21_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_start = true :=
  Tree.checkToFrom_split_eq box12112_21_gram0_run box12112_21_gram0_left_eq box12112_21_gram0_right_eq box12112_21_gram1_checked box12112_21_gram540_checked

def box12112_21 : CoherenceTree 12 := .box box12112_21_gram0

theorem box12112_21_checked : box12112_21.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (207666960161307, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (207666960161307, 207851678114774)) (t := box12112_21_gram0)
    box12112_21_start_eq box12112_21_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
