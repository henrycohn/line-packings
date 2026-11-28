module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_10_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (198516384590305, 198946249656300))

private def box35053_10_grid1 :=
  splitChild? row35053Orientation.signs box35053_10_start 4 0x321054a143902130 3 10 (-101730432819179) false

private def box35053_10_grid2 :=
  splitChild? row35053Orientation.signs box35053_10_grid1 0 0x0 1 10 (71345632063807) false

def box35053_10_gram2 : Tree 11 := .split 2 0x718484a7 3 10 (-150338341237740) (.split 2 0x809398a3 1 10 (34943350454800) (.close 33 0xa09660a4a694a0649064a083607280a164a06490a0837653607280a170a173a875a4a083765375a1a78173a875a471a4a78171a4a78171a4a78171a454a1a781a031) (.split 5 0xa0518051504185a154a1 3 10 (-174642295447020) (.close 1 0xa031) (.close 30 0x6051613050a46094607270a47653a78173a875a471a4a781a49071a4a054645354a1a781a49071a4a05454a1a781a4907184a05484a154a1a490a083))) (.split 1 0xa083 1 10 (34943350454800) (.close 37 0xa1606140643063a960a961a7a065607276a170a1a781a671762071a4619460949143607270a1a781439071a450a440a1a781a03171a464a3a043504343a1a78143a871a484a1a781a051) (.close 48 0x631060a961a56072706276a1a781a6716150762071a470a450a460946072a78171a470a4a781a49071a4a0546453a78171a454a1a781a49071a4a05454a1a78171a4a78171a4a781a4907184a05484a154a1a490a083a0518051504185a154a1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_10_gram2_checked : box35053_10_gram2.checkToFrom row35053Orientation.signs (fun _ => false) box35053_10_grid2 = true := by
  decide +kernel

private def box35053_10_grid3 :=
  splitChild? row35053Orientation.signs box35053_10_grid1 0 0x0 1 10 (71345632063807) true

def box35053_10_gram3 : Tree 11 := .split 3 0xa051a185a041 3 10 (-145999835954667) (.close 1 0xa031) (.split 5 0x71a450a454a1a78198a3 1 10 (107081972596646) (.split 32 0x73a885a475a450a4a05454a18651a49061a585a4a784a054908380a3615350a4a05454a1a781a490531071a450a4a054a08354a1a7818051a49085a184a1a051 3 10 (-123865134386923) (.close 46 0x70627632603276813261603186216021321063a961a571848193a6838653862191a0823021305310321061a5326585a470a450a4a784a05481939083a653865384a154a191a0a490215081305310521050a498a380a3a08340a1a490) (.close 51 0x732073853275326585a475a470a4a7847354a054849375635263756252818261403161a0a490328061502150823081305310521063a9529643a585a453a460a450a47354a05498a386a376a395a354a390a380a3a083a65386538453403143a0a49095405310)) (.close 36 0x527475a3a76375635263a653763254a13261425032502150a1407620a3105310521061a5738585a475a470a450a46094a784a054645384a154a150a140a1a691a781a451a051a041))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_10_gram3_checked : box35053_10_gram3.checkToFrom row35053Orientation.signs (fun _ => false) box35053_10_grid3 = true := by
  decide +kernel

def box35053_10_gram1 : Tree 11 := .split 0 0x0 1 10 (71345632063807) box35053_10_gram2 box35053_10_gram3

private theorem box35053_10_gram1_checked : box35053_10_gram1.checkToFrom row35053Orientation.signs (fun _ => false) box35053_10_grid1 = true :=
  Tree.checkToFrom_split_of box35053_10_gram2_checked box35053_10_gram3_checked

private def box35053_10_grid4 :=
  splitChild? row35053Orientation.signs box35053_10_start 4 0x321054a143902130 3 10 (-101730432819179) true

def box35053_10_gram4 : Tree 11 := .close 9 0x439664a563a543a5a465a65464a354a3a653

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_10_gram4_checked : box35053_10_gram4.checkToFrom row35053Orientation.signs (fun _ => false) box35053_10_grid4 = true := by
  decide +kernel

def box35053_10_gram0 : Tree 11 := .split 4 0x321054a143902130 3 10 (-101730432819179) box35053_10_gram1 box35053_10_gram4

private theorem box35053_10_gram0_checked : box35053_10_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_10_start = true :=
  Tree.checkToFrom_split_of box35053_10_gram1_checked box35053_10_gram4_checked

def box35053_10 : CoherenceTree 11 := .box box35053_10_gram0

theorem box35053_10_checked : box35053_10.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true := box35053_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
