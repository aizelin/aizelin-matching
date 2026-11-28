// Banc : système complet (system.v + mkTop) ; s'arrête quand le programme met done_flag (+flag=<adresse mot>) à 1,
// puis imprime les mots [lo, hi) de la RAM (+lo, +hi, adresses mot), un par ligne.
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer lo, hi, flag, cycles, n, i;
  initial begin
    if (!$value$plusargs("lo=%d", lo)) lo = 0;
    if (!$value$plusargs("hi=%d", hi)) hi = 0;
    if (!$value$plusargs("flag=%d", flag)) flag = 0;
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 200000;
    n = 0;
    while (n < cycles && dut.ram.byte0[flag] != 8'h01) begin @(posedge clk); n = n + 1; end
    $display("CYCLES %0d", n);
    for (i = lo; i < hi; i = i + 1)
      $display("S %02x%02x%02x%02x", dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    $display("END");
    $finish;
  end
endmodule
