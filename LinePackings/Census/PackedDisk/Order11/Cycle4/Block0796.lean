module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0796

private def images : List Nat := [
  0x50a8c011c74ce007184c22a919a4041198e82d3599012518486d5d120152119898d1d589de99b04022c02720c02364a8a0509008a3be8c0128c408cb9ba0a12240230f1a38806284891df58424e32040ab08a2018a3090fac260019820112f5400012006715716100a818486cdd440a0a3008fa32640298233933a404801254544ef6900ca08ce4ae702018e11a095d6402090aa49a77c404531023466ea8806411526beb1abcf16c94400902019c44416dac848828c023e8c980ce608044c5520008c119c95ce00440ca1026e230ce820801368a98952410066d5d11220e200cb9b280231c811a6b8561430248131ea2d1ed51e330112350804451933c5eea18136115148c023394464d31ac2a8138c09308b12806a224d2be2252204019b3751c03408caac6998912518047c59513a083008da2a6e35200120ad9280274c06615315090035250595af40a50019c55d58e142a0330a99a9028540671573600ce800482b64a00910019c55cd80838c81026c228007b069880cb28002518047a5910012c3be00128a4008ca63aa99c4007190204584500824398a89e758cdec1a6a032caa15104019ed84d02940803356ea100c720469ae1512804451933c5f1a25877c802516917b069980cb2d62f60d330196501046a29934c5e08bd834cc0659542930c02452eaa052518047c5950090a3008f8b26402a46121ed850098b86b980cd28004518487b6130104862a8f3c660208ca63aa99c40490a0a43aad3804e041046494720152122076d5d3a384c3020a2240414148934efa0002700cc2a62a011429410eab4f593d476c0024140613104545f2a8080518487b6130288c408d19baa03098822a71a3c460408892db57be4da1e2a1008901142930d0a3934836477a840226506d0ef50804480462398a9562901046429938d1e000906011af546146c8ef508044be8d91e2a100892014c408d19baafab6478a840226556c0ef508044824d81dea10089855b23bd4201133ab6077a840226b36c0ef508044820d91dea1008904db03bd4201124031461222f9568f6c8f1508044c9eda1e2a10089abdb23c542011207b6478a840224041310aa3a713d64d81dea100890118292910abcf5836477a84022404128cca3e334800d81dea100890000e3b54201132756076a8402240020a0a43a6d380462498a855e920142930d0a393593a076a84022404129c664ab1480020390464147,
  0x40a4a011878d1c405242428ed83ab07190204d845008a908cc4c68e0114c119c99d210a38c81026c228049504662571719d4608044c55212215019c55cd80232823392b9c004638468257590912800ce2aeac12a4801a056d5d0ab8c81026c229429500461d31738d0a808c1a66a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x307d1c1600b0090ab80307330107d18062404009116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xe910c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x1d0fee0e87f78303f843a1fdd0c0fe08607f005c3f9e2e1fd0160fdc0b87f447041b237126c1a10698d08350643f86321fc41800ca0b87f485c3fa62c1fb9150fdb8a0065c4c03242220da120ae7888836c4041c62020e410107287883583c41ae1e20d20f106a87006e434298a060e750c0fe285c4bf4283fa810912d08489784244b826298810912c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x15c3238aa3fc0520b3c2800531107fc0883fde441ff2220ff893c473c283fd2141feb0a0ff51304738963584141fec2410739107fcc8c1c66441ff4220ffa9044260843fee141fed0a0ff40a0066c500338411ad00c0ff08dc48107c24083d9122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0xc618fe6000112f09021747f84b62408589122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x2247bc10c4de48626f3338b2e99c5a1cf44c04372cbc423964211cab5043ab83710f01b891120456a8fcf3c07d816e3d134d1e09a44e804c47612a33a01309d00954e804ac74025439b8979c475ac482b9c7371273608769b0487cd8596e641e7f38a1ea890cc58de0c0c6c2b513504029a00ad4ce68c6643463)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x24a44ed25227492913948c8bfa3e4669182d0e8a9139)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x6f8d3eb802b5dc016f4df3a076e95a89b06c19347410d92aa26d0ef6268e81db25542d733164f21ea99c79fdaa2546c383dd602d38ab17e61a61e2ad15a6d67c74ab343c5996b3326f015e64016b9bc0ef98e056ac408054a0130b0e0f698707b6c05a95562f48ab17ef57c222abd155056328eaea05dd5eeefab88ea05b3bbead63a5564b4dab1816e57bcf02a98ce5587ef2aa633b54ad4629c46654a5138a5289d52944d2702f853cb2be9c119b4d2c7ba704675320516a20043508ef62796a313823329a59994c816ba581818c82cba940254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 6 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0xdcaa706e1f50e60fad731550b924521c522fe8a913a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0xdf1a7e7005713802e09be7410dd2cb77c053fbdc2e09ee16f4dd121f602d3834c3ba5e902eec8028b4b00af3cc010d80b4f6f115b35f07bb3bc33c17c2696ed651d750aa83a856a9d04de6372a631b87b7b983ec1cc55448a913b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x10e1a7e89853fc343ec22051390e1a7d8687d6c2c573a103ad706712f82134d40d6a7d8707bcc05a9f81ad3e2b17f2d7c2474be15b381ad3dc0d69c206b52b0083db8041ed40d69c60107baff72ad7fb96430e1e35587f6efd633954acafa9c466df43de0940255)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 7 126 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (40, 0x78891d3c43f0de21eec5e0ee92f07b7bc44454bc1e2a5e0fa82f091117843c23e3ab8e826f28e0678178a98cbc55385e2cbc8d13014642b8a20513510289d8b8d834642b5e2e21db0671278a1348a9c2f85dabf96c05a7c562fcdaf83f0ddabf7aed5e9176afcc3b4fedd587ecced3f7965ac7ba9c46752804c4940256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0796
