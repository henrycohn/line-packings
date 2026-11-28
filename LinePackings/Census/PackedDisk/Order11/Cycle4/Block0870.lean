module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0870

private def images : List Nat := [
  0x1390c3009482a40a122c30a4a43a12a9006721ab181849c0c2a290f33988100949aa2a1226e650068954244594900cf299cc408048555344a84009506bce683942012556268273510980cb2a0507aa55019a5809cd44aa032ca403232550467240234d8472910a80d0ab08e1224b5505161012419d59b9634c0ec2018a14dc4051068090a7180495191030937185452213012ae3098a441c02560613148950049b8c262910980958184c521e0012703098a43e8024e0613148780049b8c262910201503090ca49ee831669540448dc2430c02424aa4c486180474154a398b3426022460229c811a5464402430c02424a7d0048b0c29290e8809361854521c00122c30a4a43a4402a15799891891051006a399201150408d463a6c20152a44ce48c0452046651f19808a408cc93e91121c4019935c6b148d759b8ec2018404954899c91a88084a8f33123acced7c54349011a4804625e71acc02514243a1268804ab8d05224d5101373282444e25320401a8893d44045949090f3ce276be8a1a4808bcedac9434900f69e159286920102055c6811526808e9b14281914ab9802413338d60349e812a0465502038d091154690027199442a5120053719885522401a48129cca44046468a138c8918049284863a1510093619ca442a201ab2411cc5440a240c243292788809214c33a911101582146649e011a4a2218e85400241023298e98e697c68c2acc03081582144649e6102747208a83446056087119359840aba0822a4d118158398454d22302488388caaea0241023298e9ca350118979c6b50092408cc742b2012081194c7564242880341cca09d4200cc9ad31156003396d2a6629d40672da54c4488180454dafac1c65ce8c0112334a04009155b5ec202349284879d402510233a126a2066d24e0116371013a3142444f0409f59280461e919008c4bce358046a28887424d64e802393138d6c2026ea284889c04538c245250680809b98a1222700092408cc7416d79e1592869200487180454db0a89543008c93e29331c2011554ce266504022a698be8024902331d05a84861006941d5a090a200d07326f89db59286920004530c244a0ea80485100683993]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (85, 0x6129c1521a81521a5081e4a06129a3124ae3124af3124ad3124b63124b515239a3123b93123bd380d7e361cfd341a64341a652732730c2e970845430c3de8081e03081e6506129b0611402b78b227432a0863ed24494f08452d27432524494e084541274324052449052448330f2008642f2449520845641140cf052266020b670000c0312444312445312447312446020b3e2f46132d29f22b78c32982692743282449540864112449530845090000a91d32802359e11d32762111cd1f724e1f724a1d327c1a11d119032719047217018406129e15200d15200a130a6c111b8b0e308d0c292f0e41290c39970b1e33081e7d06129d0520e9020b680000c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (66, 0x3f43c73f1d623a10c13a12125109443f62a50862aa3f43b03f1d413f43c83f1d635109e43a10b00862e33f43e33f1d743a10ad482fa33f62e14e8390455ef10843ea081d7c470be34c283b4c283a4159de4b58f8482faa3f642d1f72494711ac455ffc3f452b0e308c0e41283f1d753a10c23a12133d11bd3d11b93d11ba3d11bb3d11be3d12623d12633a0f933a0efb430f9e0843e53d1126081d773a10ae3a0eec3f62f60843cd3d1125081d6a4159dd3f64463f45820843e63d1128081d783a10c33a0efc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (13, 0x5c1ad6483fd05a63e71f7247453ff6585fa1583f705300be550b5a560fa6550b6e484baf5300c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x910a7c8e0a558c1f028a1a4f8a1a51880a4b7922da7922db7922d77922dc7922dd7922d87922de7922d977222877222977222477222a77222577222677222b7722277723bd7723b98724fd7924d07924d17924cd7924d27924d37924ce7924d47924cf7723ba7723bb7723b67723bc7723b77723b88564b27f328b7f328c803066645f2963658c7f43557f43568040dd636580837180804be57179c77f4d036f7d837f4d046c7cdb7f4cfe7c7cd37b2a366f7d737b2a377b2a3879212679212779212079212879212979212179212a7921227720be7720bf7720b47720c07720b57720b67720c17720b7751f89751f83722ee8645b0963658361592c5e29057179c96f7d826c7cda6a2fb0692ee1672ab66728856459886365846159305e2906),
      (23, 0x980d8a980cf2980d7a970f74980ed7980f56980f20970fc0980e9e97123597110d970f75980edc980f5a980f2e9712538e0b758e0ac9880a46941a39930b94930b3e8e0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 8 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0x9a0a189a0a2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 3, 5, 5, 2, 1] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 5, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 3, 5, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x9e0b9ba00a809e0b9f9c0045)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 0, 3, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (9, 0xae1552ae15b5ad2544ab15a5ab15b1a90f70a723f4a50beaa300fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (17, 0xba1683bc125fb8121cb80f9cbc1262b80f9ebc1263b81221ba1685b81220b80fa0b61340b61341b400cfb212fbb000c5b000c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0xd13890c1643fc1457bd48871d15829be1b60d30970d15845cf09cfbe1243cc2e72ca8416c887b2be123fc47a9cc665a5c47a93c28a21c1471abe1242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0xde3c07dd7c74db6f76db6f7ed84594d783d5c28a1dd48987)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 5 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0xcc2e86e260b3e25f3ce01338)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xe70f58e70f57e70f67e40b7de40b7ce40a83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0xbe1237be122fbe1236be123d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0870
