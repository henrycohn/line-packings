module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0657

private def images : List Nat := [
  0x1008654ad06d5e961140b3a70aa46710086442d35d5af1594801a0f2b6b30288c11a134d6ef70086b42b26ac690184c22a934c5f711808552ed2be331181044aeb2b5f43004e85ab34acad1100a44af13bdb550082a4af06bce903a04309169d1ab51016122513bdb50100a122513bdb58008674af46ac69100ca44af48bcad22ac063a70aa46750082652f27c4e9b4eb1718045090d0094623ad56cd310008254ab06bce9100c884af47b4ab008c4652f27c52b12004952f13bdab20154119d14ceed01048652ef3c66b02563acdd161006008065228d2be330008a119d14cead30048232d55ce2f0114263ad0acd27100ce22a926de291008a33ad06d6690080654aad2be2903080a3a705a4670004622a934c5ed40a540118f3c6eb4d563bcdd16100650804452f33c5ed65880a3a705a4679d523bc58f5100673080b42b25a46701046552f34c5ed010c2732d48cd2bacd23bc58f5100601046532d54ce2f00004122513bdab0104a33ad14cead0008063a705a46701882742d26d5691014623ad56cd3100886442d35d5af0104c552f34c4ef2028a119d14ceed1200a952f13bcad0104a652ef3c5330118271a12bd5693008e122555ddb13004e232d55cd31011c262a92bc4e9100c822a556ddf11008833ad56cd710114063a70aa46700046232935c52f0014411a134d5af0400674aad2ac6950916011d13cead5090c012133d6ef23a0062ac8a4ce35080c452f33c4af0184483ad34d56d201cc122933c6eb01844752f14cd6d2018a122513bef501a0412ad54cded00886522556ddf1010cc12a934c5f7008c4822547ddab00904819d69d56d2014c11a134d6ef011c062a88944e30104c33ad14cd750004433a914cd6d0104642a548dded000805322e9a46701048332927de2b3004443ad48cd6d1180c222135d6ef100c463ad0acd695008264af0abce91100a322177d5b3100c8742b2bb4ab008c464af0abd2b1100833ad56cd7100886522169d5af008c472212bd5ab10088619d6acd71201cc309148caeb23140b3a70aa4670184443ad48cd6d01046532969c52f231c0b2a88944e30104a332977c53300044332927c52b000035a5d161006000002322e5a4670184463ad0acd691008642a548dded20046522169d5af008c473292bc52b008c443ad48cd6d10088332927de2b0184472212bd5ab3080e411569d22d11008619d6acd710104662a50adde9010c242a548dded40804542ce9d5a701046442b35b5f7010c2652335a5f712080549f789db531002652377a573138c085573495b7100ce44af48b4ab3080475a756ad311180475a714adb511006442b77b573,
  0x12ac801a0f2b6b30114c11a134d6ef00906232d55ce2f95df44080461a0b01186122555ddf16100eb4d3558cf1259c062a88944e30008a122513bdb50100e64d3558cf18008e34ae91adb40184475a748a56d710106553758cf300944342d34d5af0008e342a91adb2100c8552ed2be331008884aef3b5751008885aaf3b5730118e11a554aef1a36f27a04022a270094c012133a6af03142242d27d5270188284af47b56900886522976be330104e65a755a4f120182342d27d5697120062ac8a4ce35098801a512bef50104c75a713a57520186122555ddf1000c412a934c5ed0090433ad48cd6d0098a01a512bea90014223a906cd27b4eac8a840321e5008c4532d54ce2f611c0b2a88944e301882742b2bb56940a92019cd2aef12300ab523279c6910106232d55ce2f00886442b69adaf2018e11a554aef1b4eae4b08012a271008a322578bdb530090122975b5f30184483ab69a56d100ca232977c533100c822a976be330004623a756ad310100a6523279c69008c444af48bdab10088342b77b573000c2232927c52b00082342b27b569041c4309169d1ab0004a2323579d336004a23a7789d351010651196ace2f008c482254bbdab00904819d4bcd6d001c4309148c9ab0104c33a778a5750004433a748a56d510141220f3b6f33004483ad34d56d30044752f14cd6d0184c22a514bef5100c4822547ddab5100c122513bef510086522556ddf19a6a3bc58f510060100a1220f3b6b3100c4742d26d569]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x59251048de9030de9021251018634000634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x88635070634060bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xb86340a0635098bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x1312511292511186351092500f98df0e12500d0dfa0c18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x140635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x16788b157889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x20924d1896891896a71f124f1e18de1d4dc21c4e131bc5c21a45c219cdc2188ad617805e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x28922727861926063325c67b24468111876e230d942285a0210741)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x2b133e29930c2b076e2a000b298746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x33bbe932472732472b31199e30999d1d4dc71c4d931c4dc32fcf2f19cdc42e83ca2dc6bd2c836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x4d4af22fb2ad2fb2c333e4032f9db02f9dbd4a198f4c64024b98e14a199b4a19894c69154b934b4a19974997a348402548402e2f8d5e47996f47997547996347996c19cd8742f5bd4664ee45c72845c60638cb4c19cdb74445f643e4ef4292394112383f05594292094113074003c73f03613d04073e83363d040637114a19cd78350d083cdfe63be293350d583add62397245351d9e38d3e1351da43453ea3739a3351c8536c5eb351ca8346980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x513d3e2fbd3f6696f25130ec511d6a5416f1673753668b112f8d52659af0596ef95539a0596cc15539a164052d5c014363845962808e6145e260507c5f92b15e12ad5d84005c01425b008d585f9f5539a2585f9c5539a4510d515ab76b596faf585f98571aec56376b5539a3540b0f53ccc6523a841d4dc1514e4f5000024fc6fa4e002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x74c6ab7c5f907b8d4676bc067a63b178d3dd790aac778df876bc0776bc0474c6e178d39c778df776bc0575505c74c6fa6dd4d17069816dd4e9735d67690f576f538f724f467102e17103d47069806887826f538b6e4e146dd4bc6c75916b538b6a836b690e1c688da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x890b12889a0088a90688bc1186061a8792558605f57e1ca18527f48431e67e1c7c83a706844e937e1cab7e1c8983caa9822fad7e2fac81007a81008f800b0f7fc5eb7e1ca87e1c857d8782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x8f3c02324a70324a7f8e19968d996d1d4dc42fcd931c4f2f2fcdc319cdc78c03ca8bcb138a83ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0xa44aa92fafaca32fada2ce932f9c892f9caba11912a094869fb9a419cd929ef5d44664e13add679d54e99ce9819bce4f19cdc19ae91b43e4ec99a76c9527449783d298048d9783d4961486952d42950f1f4003ce9484d49303ad90f245925d6291849c90f243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x8f3c1aa5cd94325040309a791d4dc51c4ee119cdc52e83cb3263eb4003d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0xb35adb2fb2462fb252b2f2092f9d9f2f9da5b164f14c6405a11971ace3ebb164ec4c691ba1276cb04b134997a5afdd61ae62902f8d59ade4e6acd040ade4e1acca7f19cd8f99f63b4664e69cd5419cd3eb1c4e9c19cdbf9ae40543e4f1999971953bf1ab0570999912aaa7444003d294848da905513e833ea8049c37114b19cd7e350d0b3cdf943be290350d593add63a7f7b6351d9fa67209351da53453eb3739a4351c891c4e93351cab346981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb7914bb677b6925d63b58551b47245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xc34d86c85b85c34d7ec85f94c78d0bc34d8fc6763bc34d94c34d92c5f5d4c4ca70c34dbfc34dc5c34dc1c34dc719cd863cdb85bd5d61bfdd633add65c2cd2db677a3bfdd65bd5d639bdadb345541c1033ec003cbbfdd62becaa9bd5d67bcd4e9bb83cababc1ababc02b91a79b8196d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0657
