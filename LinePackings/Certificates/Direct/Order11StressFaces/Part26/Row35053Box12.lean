module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_12_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (199376114722296, 199805979788291))

private def box35053_12_grid1 :=
  splitChild? row35053Orientation.signs box35053_12_start 5 0x32105041213054a19140 3 10 (-103280678211930) false

private def box35053_12_grid2 :=
  splitChild? row35053Orientation.signs box35053_12_grid1 1 0x73a8 1 10 (71219955344185) false

private def box35053_12_grid3 :=
  splitChild? row35053Orientation.signs box35053_12_grid2 1 0x7184 3 10 (-151543329000111) false

def box35053_12_gram3 : Tree 11 := .split 3 0x809398a3a653 1 10 (36095824997577) (.split 22 0x71a4a083a78171a480a1a78171a4a08380a1a78171a4a78171a4a083a78171a480a1a78171a4a083a781a031 3 10 (-175674654394201) (.close 28 0x7320327676a575a470a4a083a6737563706275a154a180a140a1a7817381a490762060a973a871a470a4a083a653607280a170a1a781a031) (.split 3 0x607270a1a083 1 10 (18533759824273) (.close 23 0xa21021a7a26571a4a6735273526373a1a781a4903270762060a973a875a471a4a27454a173a170a140a1a781a031) (.close 13 0x409664536072706276a154a170a1762060a961a5a08380a1a031))) (.split 6 0xa0518051504161a585a154a1 3 10 (-175674654394201) (.close 1 0xa031) (.split 4 0x9183a49098a3a083 1 10 (53657890170881) (.close 16 0x706276a170a1a78171a46094645354a1a78171a4a781a49071a440a1a781a051) (.close 23 0x1063607270a47653a78173a875a471a4609454a1a781a49061a571a471848193645384a19031a49091a3a781a031)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_12_gram3_checked : box35053_12_gram3.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid3 = true := by
  decide +kernel

private def box35053_12_grid4 :=
  splitChild? row35053Orientation.signs box35053_12_grid2 1 0x7184 3 10 (-151543329000111) true

def box35053_12_gram4 : Tree 11 := .split 1 0xa083 1 10 (36095824997577) (.close 37 0x61406430613060946072706270a1a78164a0a64071a476a3607273a170a1a78171a476a373a1a78171a4609440a1a781a03171a464a3a643a04343a1a781435143a871a484a1a781a051) (.split 6 0xa083a0518051504185a154a1 3 10 (-127412003606021) (.split 6 0xa49086a950a498a3a083a653 1 10 (53657890170881) (.close 24 0x706270a1a7817681615071a4609490838653645354a140a1a78143a0a4905310431071a480a350a140a1a781a051a031) (.close 38 0x706360727062762070a476536072706240a1a781a49075a471a470a46094a0547653645354a140a1a781a49073a843a875a47184908384a154a140a1a781a49071a480a3908380a1a781a051)) (.close 2 0x10a3a031))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_12_gram4_checked : box35053_12_gram4.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid4 = true := by
  decide +kernel

def box35053_12_gram2 : Tree 11 := .split 1 0x7184 3 10 (-151543329000111) box35053_12_gram3 box35053_12_gram4

private theorem box35053_12_gram2_checked : box35053_12_gram2.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid2 = true :=
  Tree.checkToFrom_split_of box35053_12_gram3_checked box35053_12_gram4_checked

private def box35053_12_grid5 :=
  splitChild? row35053Orientation.signs box35053_12_grid1 1 0x73a8 1 10 (71219955344185) true

def box35053_12_gram5 : Tree 11 := .split 3 0xa051a185a041 3 10 (-146938660437815) (.close 1 0xa031) (.split 4 0x75a450a454a198a3 1 10 (106181712907652) (.split 42 0x71a450a4a05480a39083a781a49071a4a05480a3908354a1a781a490a05480a3908354a1a490a05480a3908354a150a4a05480a3a490a05454a1a490a05454a1a49071a450a4a054a08354a1a49080a484a1a051 3 10 (-125109669324873) (.close 96 0x731073a8709660837653867260727062826197a021606150a74097407620738585a475a470a46094a784718490837563865376536072706284a1a4908230762073a875a470a46094a784a05480a38193908376536453706284a154a1a78191a0a490531073a885a475a471a450a46094a784a05480a3819390837653645384a154a1a78191a0a490531073a875a471a450a4a784a05480a38193908354a1a7814031a49086a971a450a4a05498a391a380a3a0839083a65354a143a1a781a490) (.close 29 0x7062762070a46094a784a05476a3849390837062403164a0a49063a943a864a543a560a4a7847354a05498a354a390a380a3a083a653403143a0)) (.close 37 0x4275527475a3a76375635263a653763254a1326142a0425032502150a1307620a3105310521061a575a470a450a46094a7847354a054645384a154a143a150a140a1a691a451a051a041))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_12_gram5_checked : box35053_12_gram5.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid5 = true := by
  decide +kernel

def box35053_12_gram1 : Tree 11 := .split 1 0x73a8 1 10 (71219955344185) box35053_12_gram2 box35053_12_gram5

private theorem box35053_12_gram1_checked : box35053_12_gram1.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid1 = true :=
  Tree.checkToFrom_split_of box35053_12_gram2_checked box35053_12_gram5_checked

private def box35053_12_grid6 :=
  splitChild? row35053Orientation.signs box35053_12_start 5 0x32105041213054a19140 3 10 (-103280678211930) true

def box35053_12_gram6 : Tree 11 := .close 9 0x605454a3649363a943a843a6a39664a3a653

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_12_gram6_checked : box35053_12_gram6.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_grid6 = true := by
  decide +kernel

def box35053_12_gram0 : Tree 11 := .split 5 0x32105041213054a19140 3 10 (-103280678211930) box35053_12_gram1 box35053_12_gram6

private theorem box35053_12_gram0_checked : box35053_12_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_12_start = true :=
  Tree.checkToFrom_split_of box35053_12_gram1_checked box35053_12_gram6_checked

def box35053_12 : CoherenceTree 11 := .box box35053_12_gram0

theorem box35053_12_checked : box35053_12.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true := box35053_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
