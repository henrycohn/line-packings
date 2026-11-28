module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0496

private def images : List Nat := [
  0x8d66e68907510008cdcd120ea200008b9a241d44019c06121548d7265006145c82ae70918406a08aa3d8e01853820abaca1472ccc1a480008c4621517d2401208a33233a38109396660d24042a6101a822a4f1380824e0a3b6a0818406a08a93eae84d6660d24041d2aaccc1a4807300614e082aea0600c28b9055cc0e3004c2222a9d61272ccc1a480a424e599834900084848301ea2310282a4023e8c3100c548487d6067544604d844c56814954011f16184802892a30ef851cc010c254910aba024181251190a88c0730899ae1230808511947c91033840ab08aaba66608115111030102a49456b9c6030949a46b84102302ae22e6d100c892a8f8b0801198e22a71a204034a08a35ea2225033840ab08a442a670813611406384622215929d48090604944638d0654044cd42ab170938c81008a0128c1222f9180671182546b243a15330409a88803a6660811511040284861a1375080608ca43ab090006101c822a0d001c24181051180020ce1022c2280412912834efa0040411d051db3001c66081151102401c6941656d1c6a22001364a22052740065d584301c241150ac980110cc43a6bac048038d0aacad938d0448026d1447504604d844c568141d501973611d03081241154699c06129348d7083846055844cd6020a08549a77d0041290c93cf1a08064408aabe4c01142430d09ba8033910009b251004608ca43ab0900462310aa3e50122003288ea32401208a33251a3802400ca23a2c901d09accc1a480000c2411507c980101c6441656c8d2700881322aa08109548869dea14100238ca9b2a29280441995740d0700881328a922423020e22ead754c204104549b035112009af5104e02094828ed9890a0120664dd503082438d25c28030184839235c80682240135ea2094041a50695f4122003288e9b2947426b33069200061114e64533a2202302ae22e6d01046431d05ce8292006511d1650d04004e22a6ca8a0e019046515250054411913cdce84aab33069201c603090aa46b93a02302ac2266b0384604d844c560408c08388b9b44044a86834ab701c61020822a4d83a42418145118020986551c98c8ce02050928ada8044628ce9a6b01200a2424c3bea202914349e56c208a99c204d84501d0120c09288c0180c23a691ae00808c0730899ac08819c204d845100c121c654a150128814946741a243c80928cca44047a04a91a156804e0190464950,
  0x184c720ab8d5d3834483a8809bab0689075101474e0d120ea2020eac9a241d44001d3834483a880]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 5 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 3, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 3, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 1, 0, 0, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 0, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 3, 3, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 1, 0, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 1, 0, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x20ada00c5508062b3400003b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x102698070cef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3d134185866782c6fd279548f3b907b9cd739473035c750c930b0cc7058df70e6b9ce715e3037153d94a1e18da0b1c6d058510011e8ce1e2cd654ec682a76332f18194a9ecc40b266008812f82c997408f4140b0a0a058e2d429e1257a5492bf82493f8014902d8e6053852413c3981462712c79389668b227c657119a2941e49556a2ca507942b55f414904e146054c9c4b384d5e440b2c05135790c941302496520230a9c91414b44e035443065f10012009c063082d18033878c1f20088595ff0791d1a3b5a3e14902c8e6058c6cb3601a821f1a2d4b0ce0f7056ae103011140a3bb90bdd6ec591d282b55f714904d051df841e0a362701a81283f388876b44004b21f303b0e072686a081424bab819163a0b2bf7051e76424bab61102d307828e83406f0140be40a065b),
      (18, 0x11a4b608b590845ac83a20a3d4f850647c28334192b721d64450a50648325700b1c211e55238ee41f2815aed40acc01f0a2c8fe402e7c28b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x1381f5a9c2aa13587d426caa713122749791484a48bfa4c31fd2000228e9122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x69965034ca9d9a654c0832605092f1934178c1a0bc70cd2ce6679011334b3189c4c1e4e26a5650cecb20bcd18e574279549162907b30a0b5180c59ac067ac5f05b28ce0f68ccbd2266651d5e40bbaddddf5771d2ab9816e5bbcf02d05975565138ab289a582cafab963dd663bd8b05a8c572cccab4554156513a5711992aad462a18ce4cc7ef2a8633b19c1ed8d16a54ccbf7a30111553c750291ddf544b4da2002540881458440b5c140c0ca0119b5008cea8046654017c29e0043)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x4692d3389525c78a91ce254981e2a478f15241064ab4e2549542945920c95742c707ee054e1791131381538dc0a9c4f954de7b10b53815391e891be16199a0b1bf33815379e444bce054e0702a6f858df65e0aa9a3c54913715348b154f4c00a3a60051e72024b3895258d65512ee2ce6162a9e3b4cb04c00a3460051b30028e3a814b478a8d83c546e249fbf378910478a8dae848b92b88ad0b154c5bc487ae25473702a450f151adcc130c3c546f230a9c1801459b8039a60051772024bb700821c4a8e2e254721f1faeb81522078a8d03c546a6f1287b81522478a8d22c552f1806f18b154c1bc48726005146e00e41801455b608b21c0e2b6c2a9735954b5aa06220f0516)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x12618f690000e854896c2424120e121307090a808008c2423fe0e12050508fc8184a1c04003a02002101000f808006bfc233dfa0008fb9116)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0496
