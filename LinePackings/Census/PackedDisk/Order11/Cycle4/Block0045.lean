module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0045

private def images : List Nat := [
  0x1390c3008a95620a122c3090e9ae12a900672c69601849c0c243eab339881008a8d64b1a64f6d604019634c1b59b880319cc4080454e3444a840094f3c58683942011899d2a37b131928803247172e746100688dec4ce8a200c403232551c919c0234d84742ab480d0ab08e92c69550516100674d359b9634c0803358a14dc401a154890a7180464675030937184885573012ae309106adc0256061224d5d0049b8c2441ab98095818487b560012703090f6ae8024e06121ed580049b8c2441ab20150309127b6af8b5479d102011c2430c022a919cc4861804551f1abdaa3c64810080229c8119919d402430c0229f19d0048b0c243a6b8809361848755600122c3090e9ae4402a157a467689105100664aaf01150408ce9d5ac20152a45233bc0452046646757008a408cca466e121c401991ac95148d759b88033584049548a4677a88084a8f48cedacced7c54400911a48046246b718c025142449af88804ab8d093569510137329138d225320401a4faa5440459493ce34ce276be8a200488bcedac9440090f69e159288012102055c6849a55808e9b14245227ab980241235c8c0349e81299589502038d0951a559002719949452b20053719948a56401a4812a917b4046468a1224f3980492848855af10093619d0aad2201ab2411517b40a240c2449eda88809214ca44ef110158215279da011a4a222156bc002410233a6b68e697c68c3008a3081582152795a6102747220d2ac460560874d6569840aba08934ab1181583993495623024883aab2b6a02410233a6b6ca35011891adc650092408d0ab5f201208119d55b6424288033291789d4200cc4c64a15600339699b0829d40672d31610488180453eb2645e754aad4080434a040090d7d14c20234929e71a54025102349af8a6276566f5080471013a315138d3148dd49ada6012919008c48d6e30046a2888935f164e80239235c0cc2026ea2a271a404538c2441b5980809b98a89c6900092408d05b5ed79e15928801204871804542b2609543008c8a66e331c2011538d1066504022a2f92280249023416d7a8486100675671a090a200cc9c5ef89db59288012004530c243ab3880485100664e2f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (85, 0x6129c1521a81521a5081e4a06129a3024ae3024af3024ad3024b63024b515239a3023b93023bd380d7e361cfd341a64341a652732730c2e970845430c3de8081e03081e6506129b0611402b78b227432a0863ed25494f08452d27432525494e084541274324302449302448330f2008642f2549520845641140cf052266020b670000c0302444302445302447302446020b3e2f46132d29f22b78c32882692743282549540864112549530845090000a91d32802359e11d32762111cd1f724e1f724a1d327c1a11d119032719047217018406129e15200d15200a130a6c111b8b0e308d0c292f0e41290c39970b1e33081e7d06129d0520e9020b680000c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (66, 0x3f43c73f1d623a10c13a12125109443f62a50862aa3f43b03f1d413f43c83f1d635109e43a10b00862e33f43e33f1d743a10ad482fa33f62e14e8390455ef10843ea081d7c470be34c283b4c283a4159de4b58f8482faa3f642d1f72494711ac455ffc3f452b0e308c0e41283f1d753a10c23a12133d11bd3d11b93d11ba3d11bb3d11be3d12623d12633a0f933a0efb430f9e0843e53d1126081d773a10ae3a0eec3f62f60843cd3d1125081d6a4159dd3f64463f45820843e63d1128081d783a10c33a0efc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (13, 0x5c1ad6483fd05a63e71f7247453ff6585fa1583f705300be550b5a560fa6550b6e484baf5300c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x910a7c8e0a558c1f028a1a4f8a1a51880a4b7922da7922db7922d77922dc7922dd7922d87922de7922d977222877222977222477222a77222577222677222b7722277723bd7723b98724fd7924d07924d17924cd7924d27924d37924ce7924d47924cf7723ba7723bb7723b67723bc7723b77723b88564b27f328b7f328c803066645f2963658c7f43557f43568040dd636580837180804be57179c77f4d036f7d837f4d046c7cdb7f4cfe7c7cd37b2a366f7d737b2a377b2a3879212679212779212079212879212979212179212a7921227720be7720bf7720b47720c07720b57720b67720c17720b7751f89751f83722ee8645b0963658361592c5e29057179c96f7d826c7cda6a2fb0692ee1672ab66728856459886365846159305e2906),
      (23, 0x980d8a980cf2980d7a970f74980ed7980f56980f20970fc0980e9e97123597110d970f75980edc980f5a980f2e9712538e0b758e0ac9880a46941a39930b94930b3e8e0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 8 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0x9a0a189a0a2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x9e0b9ba00a809e0b9f9c0045)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 1, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (9, 0xae1552ae15b5ac2544ab15a5ab15b1a90f70a623f4a50beaa300fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (17, 0xba1683bc125fb8121cb80f9cbc1262b80f9ebc1263b81221ba1685b81220b80fa0b61340b61341b400cfb212fbb000c5b000c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0xd03890c1643fc1457bd48871d05829be1b60d20970d05845ce09cfbe1243cc2e72ca8416c887b2be123fc47a9cc665a5c47a93c28a21c1471abe1242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0xde3c07dc7c74da6f76da6f7ed84594d783d5c28a1dd48987)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 5 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0xcc2e86e260b3e25f3ce01338)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xe70f58e70f57e70f67e40b7de40b7ce40a83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0xbe1237be122fbe1236be123d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 0, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0045
